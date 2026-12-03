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
def q11EdgeS001G029082F04U : Rat := ((86484793248956334989 : Rat) / 12535586291083805000)
def q11EdgeS001G029082F04LogArgument : Rat := ((7481952189178130529610151285155185630121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082F04AtanArgument : Rat := ((86484793248956334989 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082F04U_exact : q11EdgeS001G029082X + frequencyEdge 4 = q11EdgeS001G029082F04U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 2 + (9 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (86484793248956334989 : Int) * 12535586291083805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G029082X + frequencyEdge 4) = N3.frac (86484793248956334989) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082F04U = N3.frac (86484793248956334989) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86484793248956334989 : Int) * 12535586291083805000 = (86484793248956334989 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X + frequencyEdge 4) = q11EdgeS001G029082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082F04LogArgument_exact : q11EdgeS001G029082F04U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082F04LogArgument := by
  have hBridge1 : q11EdgeS001G029082F04U = N3.frac (86484793248956334989) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86484793248956334989 : Int) * (86484793248956334989 : Int) * (157140923661208226299241533278025000000 : Int) = (7479619463314723257103901285155185630121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082F04U * q11EdgeS001G029082F04U) = N3.frac (7479619463314723257103901285155185630121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04U ^ 2) = (q11EdgeS001G029082F04U * q11EdgeS001G029082F04U) := pow_two q11EdgeS001G029082F04U
  have hBridge8 : (q11EdgeS001G029082F04U ^ 2) = N3.frac (7479619463314723257103901285155185630121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7479619463314723257103901285155185630121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (7481952189178130529610151285155185630121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082F04U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (7481952189178130529610151285155185630121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082F04LogArgument = N3.frac (7481952189178130529610151285155185630121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7481952189178130529610151285155185630121 : Int) * 157140923661208226299241533278025000000 = (7481952189178130529610151285155185630121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082F04U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082F04AtanArgument_exact : q11EdgeS001G029082F04U / q11EdgeS001G029082Y = q11EdgeS001G029082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G029082F04U = N3.frac (86484793248956334989) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86484793248956334989 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (86484793248956334989 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082F04U / q11EdgeS001G029082Y) = N3.frac (86484793248956334989) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082F04AtanArgument = N3.frac (86484793248956334989) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86484793248956334989 : Int) * 1527326377500000000 = (86484793248956334989 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082F04U / q11EdgeS001G029082Y) = q11EdgeS001G029082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082F04LogK : Int := 6
def q11EdgeS001G029082F04LogDown : Rat := ((817985263521 : Rat) / 1099511627776)
def q11EdgeS001G029082F04LogUp : Rat := ((408992631761 : Rat) / 549755813888)
def q11EdgeS001G029082F04LogY : Rat := ((-281526364255 : Rat) / 1917496891297)
theorem q11EdgeS001G029082F04LogK_exact : logRed q11EdgeS001G029082F04LogArgument = q11EdgeS001G029082F04LogK := by
  have hBridge1 : q11EdgeS001G029082F04LogArgument = N3.frac (7481952189178130529610151285155185630121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-76875291739178096206272782898813983719 : Int) * 7481952189178130529610151285155185630121 + (3660263946021587125759809552326622221570 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082F04LogArgument.num = (7481952189178130529610151285155185630121 : Int) ∧ q11EdgeS001G029082F04LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-76875291739178096206272782898813983719) (3660263946021587125759809552326622221570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7481952189178130529610151285155185630121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7481952189178130529610151285155185630121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7481952189178130529610151285155185630121 = 132 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7481952189178130529610151285155185630121 : Int) * 1 * (10057019114317326483151458129793600000000 : Int) = (7481952189178130529610151285155185630121 : Int) * 157140923661208226299241533278025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082F04LogArgument / pow2z (6 : Int)) = N3.frac (7481952189178130529610151285155185630121) (10057019114317326483151458129793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7481952189178130529610151285155185630121 : Int) * 3 ≤ (4 : Int) * 10057019114317326483151458129793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17782219889734914343775378663708843109637 rfl
  have hBridge42 : (q11EdgeS001G029082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10057019114317326483151458129793600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10057019114317326483151458129793599999999 rfl
  have hInt45 : (2 : Int) * 10057019114317326483151458129793600000000 ≤ (7481952189178130529610151285155185630121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2331818338899738622527537595878356890363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 126 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G029082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7481952189178130529610151285155185630121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G029082F04LogDown_exact : rdn (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK) = q11EdgeS001G029082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogArgument = N3.frac (7481952189178130529610151285155185630121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10057019114317326483151458129793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7481952189178130529610151285155185630121 : Int) * 1 * (10057019114317326483151458129793600000000 : Int) = (7481952189178130529610151285155185630121 : Int) * 157140923661208226299241533278025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK) = N3.frac (7481952189178130529610151285155185630121) (10057019114317326483151458129793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10057019114317326483151458129793600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817985263521 : Int) * 10057019114317326483151458129793600000000 ≤ (7481952189178130529610151285155185630121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4860662895420761379980779602519365840896 rfl
  have hInt18 : (7481952189178130529610151285155185630121 : Int) * 1099511627776 < ((817985263521 : Int)+1) * 10057019114317326483151458129793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5196356218896565103170678527274234159103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK)) = N3.frac (817985263521) 1099511627776 := root129_rdn_cert (817985263521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F04LogDown = N3.frac (817985263521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817985263521 : Int) * 1099511627776 = (817985263521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK)) = q11EdgeS001G029082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F04LogUp_exact : rup (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK) = q11EdgeS001G029082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogArgument = N3.frac (7481952189178130529610151285155185630121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10057019114317326483151458129793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7481952189178130529610151285155185630121 : Int) * 1 * (10057019114317326483151458129793600000000 : Int) = (7481952189178130529610151285155185630121 : Int) * 157140923661208226299241533278025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK) = N3.frac (7481952189178130529610151285155185630121) (10057019114317326483151458129793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10057019114317326483151458129793600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817985263522 : Int)-1) * 10057019114317326483151458129793600000000 < (7481952189178130529610151285155185630121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4860662895420761379980779602519365840895 rfl
  have hInt18 : (7481952189178130529610151285155185630121 : Int) * 1099511627776 ≤ (817985263522 : Int) * 10057019114317326483151458129793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5196356218896565103170678527274234159104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK)) = N3.frac (817985263522) 1099511627776 := root129_rup_cert (817985263522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F04LogUp = N3.frac (408992631761) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817985263522 : Int) * 549755813888 = (408992631761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082F04LogArgument / pow2z q11EdgeS001G029082F04LogK)) = q11EdgeS001G029082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F04LogY_exact : logCoordinate q11EdgeS001G029082F04LogDown = q11EdgeS001G029082F04LogY := by
  have hBridge1 : q11EdgeS001G029082F04LogDown = N3.frac (817985263521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817985263521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281526364255 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082F04LogDown - (1 : Rat)) = N3.frac (-281526364255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817985263521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917496891297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082F04LogDown + (1 : Rat)) = N3.frac (1917496891297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281526364255 : Int) * 1099511627776 * (1917496891297 : Int) = (-281526364255 : Int) * 1099511627776 * (1917496891297 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082F04LogDown - (1 : Rat)) / (q11EdgeS001G029082F04LogDown + (1 : Rat))) = N3.frac (-281526364255) (1917496891297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082F04LogDown = ((q11EdgeS001G029082F04LogDown - (1 : Rat)) / (q11EdgeS001G029082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082F04LogDown = N3.frac (-281526364255) (1917496891297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt23 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281526364255 : Int) * 1917496891297 = (-281526364255 : Int) * 1917496891297 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082F04LogDown = q11EdgeS001G029082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082F04LogH0 : Rat := ((469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732 : Rat) / 465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957)
def q11EdgeS001G029082F04LogH1 : Rat := ((42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151 : Rat) / 126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373)
def q11EdgeS001G029082F04LogH2 : Rat := ((34985616920343243790437141943242936051664098712001395537988651208765272747872 : Rat) / 172230971031905209947323610978299654798329818203191422345922941679925369414985)
def q11EdgeS001G029082F04LogH3 : Rat := ((1361197309412404341112803654672861617931770964075119 : Rat) / 9368539856257320683910952552456780292760578066778933)
def q11EdgeS001G029082F04LogH4 : Rat := ((41158051453405999853109524 : Rat) / 364002638485232244399878691)
def q11EdgeS001G029082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F04LogP1 : Rat := ((79257093770638941705025 : Rat) / 3676794328133659034342209)
def q11EdgeS001G029082F04LogP2 : Rat := ((6281686912967854138157868456890920254110250625 : Rat) / 13518816531395845142728647261842395804849318999681)
def q11EdgeS001G029082F04LogP3 : Rat := ((497868248698888676170265624857178959626073912001428616048667571890625 : Rat) / 49705907945715789306586900715237995612793598327039371528404889373715835329)
def q11EdgeS001G029082F04LogP4 : Rat := ((39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625 : Rat) / 182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761)
def q11EdgeS001G029082F04LogP5 : Rat := ((3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625 : Rat) / 671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049)
def q11EdgeS001G029082F04LogP6 : Rat := ((247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625 : Rat) / 2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241)
theorem q11EdgeS001G029082F04LogH6_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 6 0 = q11EdgeS001G029082F04LogH6 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082F04LogH5_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 5 1 = q11EdgeS001G029082F04LogH5 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79257093770638941705025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3676794328133659034342209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH6)) = q11EdgeS001G029082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 5 0 q11EdgeS001G029082F04LogH6 q11EdgeS001G029082F04LogH5 q11EdgeS001G029082F04LogH6_exact hBridge32
theorem q11EdgeS001G029082F04LogH4_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 4 2 = q11EdgeS001G029082F04LogH4 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH4 = N3.frac (41158051453405999853109524) (364002638485232244399878691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40444737609470249377764299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79257093770638941705025 : Int) * (1 : Int) * (40444737609470249377764299 : Int) = (79257093770638941705025 : Int) * 3676794328133659034342209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH5) = N3.frac (79257093770638941705025) (40444737609470249377764299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40444737609470249377764299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364002638485232244399878691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40444737609470249377764299 + (79257093770638941705025 : Int) * 9) * (364002638485232244399878691 : Int) = (41158051453405999853109524 : Int) * 9 * 40444737609470249377764299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH5)) = N3.frac (41158051453405999853109524) (364002638485232244399878691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364002638485232244399878691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364002638485232244399878691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41158051453405999853109524 : Int) * 364002638485232244399878691 = (41158051453405999853109524 : Int) * 364002638485232244399878691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH5)) = q11EdgeS001G029082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 4 1 q11EdgeS001G029082F04LogH5 q11EdgeS001G029082F04LogH4 q11EdgeS001G029082F04LogH5_exact hBridge32
theorem q11EdgeS001G029082F04LogH3_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 3 3 = q11EdgeS001G029082F04LogH3 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH3 = N3.frac (1361197309412404341112803654672861617931770964075119) (9368539856257320683910952552456780292760578066778933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F04LogH4 = N3.frac (41158051453405999853109524) (364002638485232244399878691) := rfl
  have hInt19 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364002638485232244399878691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1338362836608188669130136078922397184680082580968419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79257093770638941705025 : Int) * (41158051453405999853109524 : Int) * (1338362836608188669130136078922397184680082580968419 : Int) = (3262067543459381711809653678637776178812626158100 : Int) * 3676794328133659034342209 * 364002638485232244399878691 := rfl
  have hBridge23 : ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH4) = N3.frac (3262067543459381711809653678637776178812626158100) (1338362836608188669130136078922397184680082580968419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1338362836608188669130136078922397184680082580968419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9368539856257320683910952552456780292760578066778933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1338362836608188669130136078922397184680082580968419 + (3262067543459381711809653678637776178812626158100 : Int) * 7) * (9368539856257320683910952552456780292760578066778933 : Int) = (1361197309412404341112803654672861617931770964075119 : Int) * 7 * 1338362836608188669130136078922397184680082580968419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH4)) = N3.frac (1361197309412404341112803654672861617931770964075119) (9368539856257320683910952552456780292760578066778933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9368539856257320683910952552456780292760578066778933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9368539856257320683910952552456780292760578066778933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1361197309412404341112803654672861617931770964075119 : Int) * 9368539856257320683910952552456780292760578066778933 = (1361197309412404341112803654672861617931770964075119 : Int) * 9368539856257320683910952552456780292760578066778933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH4)) = q11EdgeS001G029082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 3 2 q11EdgeS001G029082F04LogH4 q11EdgeS001G029082F04LogH3 q11EdgeS001G029082F04LogH4_exact hBridge32
theorem q11EdgeS001G029082F04LogH2_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 2 4 = q11EdgeS001G029082F04LogH2 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH2 = N3.frac (34985616920343243790437141943242936051664098712001395537988651208765272747872) (172230971031905209947323610978299654798329818203191422345922941679925369414985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F04LogH3 = N3.frac (1361197309412404341112803654672861617931770964075119) (9368539856257320683910952552456780292760578066778933) := rfl
  have hInt19 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9368539856257320683910952552456780292760578066778933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34446194206381041989464722195659930959665963640638284469184588335985073882997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79257093770638941705025 : Int) * (1361197309412404341112803654672861617931770964075119 : Int) * (34446194206381041989464722195659930959665963640638284469184588335985073882997 : Int) = (107884542792440360194483949516601018399627014272622213760812574556039772975 : Int) * 3676794328133659034342209 * 9368539856257320683910952552456780292760578066778933 := rfl
  have hBridge23 : ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH3) = N3.frac (107884542792440360194483949516601018399627014272622213760812574556039772975) (34446194206381041989464722195659930959665963640638284469184588335985073882997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34446194206381041989464722195659930959665963640638284469184588335985073882997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172230971031905209947323610978299654798329818203191422345922941679925369414985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34446194206381041989464722195659930959665963640638284469184588335985073882997 + (107884542792440360194483949516601018399627014272622213760812574556039772975 : Int) * 5) * (172230971031905209947323610978299654798329818203191422345922941679925369414985 : Int) = (34985616920343243790437141943242936051664098712001395537988651208765272747872 : Int) * 5 * 34446194206381041989464722195659930959665963640638284469184588335985073882997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH3)) = N3.frac (34985616920343243790437141943242936051664098712001395537988651208765272747872) (172230971031905209947323610978299654798329818203191422345922941679925369414985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172230971031905209947323610978299654798329818203191422345922941679925369414985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172230971031905209947323610978299654798329818203191422345922941679925369414985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34985616920343243790437141943242936051664098712001395537988651208765272747872 : Int) * 172230971031905209947323610978299654798329818203191422345922941679925369414985 = (34985616920343243790437141943242936051664098712001395537988651208765272747872 : Int) * 172230971031905209947323610978299654798329818203191422345922941679925369414985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH3)) = q11EdgeS001G029082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 2 3 q11EdgeS001G029082F04LogH3 q11EdgeS001G029082F04LogH2 q11EdgeS001G029082F04LogH3_exact hBridge32
theorem q11EdgeS001G029082F04LogH1_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 1 5 = q11EdgeS001G029082F04LogH1 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH1 = N3.frac (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151) (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F04LogH2 = N3.frac (34985616920343243790437141943242936051664098712001395537988651208765272747872) (172230971031905209947323610978299654798329818203191422345922941679925369414985) := rfl
  have hInt19 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172230971031905209947323610978299654798329818203191422345922941679925369414985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79257093770638941705025 : Int) * (34985616920343243790437141943242936051664098712001395537988651208765272747872 : Int) * (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) = (554571664175859372682216478016421310360031723899653626248970440828830992812029036510394900524091360 : Int) * 3676794328133659034342209 * 172230971031905209947323610978299654798329818203191422345922941679925369414985 := rfl
  have hBridge23 : ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH2) = N3.frac (554571664175859372682216478016421310360031723899653626248970440828830992812029036510394900524091360) (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 + (554571664175859372682216478016421310360031723899653626248970440828830992812029036510394900524091360 : Int) * 3) * (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) = (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151 : Int) * 3 * 126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH2)) = N3.frac (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151) (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151 : Int) * 126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 = (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151 : Int) * 126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH2)) = q11EdgeS001G029082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 1 4 q11EdgeS001G029082F04LogH2 q11EdgeS001G029082F04LogH1 q11EdgeS001G029082F04LogH2_exact hBridge32
theorem q11EdgeS001G029082F04LogH0_exact : hsum (q11EdgeS001G029082F04LogY ^ 2) 0 6 = q11EdgeS001G029082F04LogH0 := by
  have hBridge1 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt2 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge6 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge8 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F04LogH0 = N3.frac (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732) (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F04LogH1 = N3.frac (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151) (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373) := rfl
  have hInt19 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79257093770638941705025 : Int) * (42771762158779966588676486713514715748124835180894090163786154166106324152897004518012102964965598151 : Int) * (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) = (3389965564153890103356853974273176439602885614788452917187061453243960696028553186055886249549127218869966596393068927408775 : Int) * 3676794328133659034342209 * 126651571483812321647982810706494883313294410370983309612611551175832479480254926444505124193324520373 := rfl
  have hBridge23 : ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH1) = N3.frac (3389965564153890103356853974273176439602885614788452917187061453243960696028553186055886249549127218869966596393068927408775) (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 + (3389965564153890103356853974273176439602885614788452917187061453243960696028553186055886249549127218869966596393068927408775 : Int) * 1) * (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) = (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732 : Int) * 1 * 465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH1)) = N3.frac (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732) (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732 : Int) * 465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 = (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732 : Int) * 465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F04LogY ^ 2) * q11EdgeS001G029082F04LogH1)) = q11EdgeS001G029082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 0 5 q11EdgeS001G029082F04LogH1 q11EdgeS001G029082F04LogH0 q11EdgeS001G029082F04LogH1_exact hBridge32
theorem q11EdgeS001G029082F04LogP0_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F04LogP0 := by
  have hBridge1 : q11EdgeS001G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082F04LogP1_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F04LogP1 := by
  have hBridge1 : q11EdgeS001G029082F04LogP1 = N3.frac (79257093770638941705025) (3676794328133659034342209) := rfl
  have hBridge2 : q11EdgeS001G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt4 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge8 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge10 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79257093770638941705025 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1 * 3676794328133659034342209 := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogP0 * (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79257093770638941705025 : Int) * 3676794328133659034342209 = (79257093770638941705025 : Int) * 3676794328133659034342209 := rfl
  have hBridge19 : (q11EdgeS001G029082F04LogP0 * (q11EdgeS001G029082F04LogY ^ 2)) = q11EdgeS001G029082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 0 q11EdgeS001G029082F04LogP0 q11EdgeS001G029082F04LogP1 q11EdgeS001G029082F04LogP0_exact hBridge19
theorem q11EdgeS001G029082F04LogP2_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F04LogP2 := by
  have hBridge1 : q11EdgeS001G029082F04LogP2 = N3.frac (6281686912967854138157868456890920254110250625) (13518816531395845142728647261842395804849318999681) := rfl
  have hBridge2 : q11EdgeS001G029082F04LogP1 = N3.frac (79257093770638941705025) (3676794328133659034342209) := rfl
  have hBridge3 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt4 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge8 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge10 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge9.trans hBridge8
  have hInt11 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13518816531395845142728647261842395804849318999681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79257093770638941705025 : Int) * (79257093770638941705025 : Int) * (13518816531395845142728647261842395804849318999681 : Int) = (6281686912967854138157868456890920254110250625 : Int) * 3676794328133659034342209 * 3676794328133659034342209 := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogP1 * (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (6281686912967854138157868456890920254110250625) (13518816531395845142728647261842395804849318999681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13518816531395845142728647261842395804849318999681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13518816531395845142728647261842395804849318999681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6281686912967854138157868456890920254110250625 : Int) * 13518816531395845142728647261842395804849318999681 = (6281686912967854138157868456890920254110250625 : Int) * 13518816531395845142728647261842395804849318999681 := rfl
  have hBridge19 : (q11EdgeS001G029082F04LogP1 * (q11EdgeS001G029082F04LogY ^ 2)) = q11EdgeS001G029082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 1 q11EdgeS001G029082F04LogP1 q11EdgeS001G029082F04LogP2 q11EdgeS001G029082F04LogP1_exact hBridge19
theorem q11EdgeS001G029082F04LogP3_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F04LogP3 := by
  have hBridge1 : q11EdgeS001G029082F04LogP3 = N3.frac (497868248698888676170265624857178959626073912001428616048667571890625) (49705907945715789306586900715237995612793598327039371528404889373715835329) := rfl
  have hBridge2 : q11EdgeS001G029082F04LogP2 = N3.frac (6281686912967854138157868456890920254110250625) (13518816531395845142728647261842395804849318999681) := rfl
  have hBridge3 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt4 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge8 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge10 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge9.trans hBridge8
  have hInt11 : (13518816531395845142728647261842395804849318999681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49705907945715789306586900715237995612793598327039371528404889373715835329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6281686912967854138157868456890920254110250625 : Int) * (79257093770638941705025 : Int) * (49705907945715789306586900715237995612793598327039371528404889373715835329 : Int) = (497868248698888676170265624857178959626073912001428616048667571890625 : Int) * 13518816531395845142728647261842395804849318999681 * 3676794328133659034342209 := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogP2 * (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (497868248698888676170265624857178959626073912001428616048667571890625) (49705907945715789306586900715237995612793598327039371528404889373715835329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49705907945715789306586900715237995612793598327039371528404889373715835329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49705907945715789306586900715237995612793598327039371528404889373715835329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497868248698888676170265624857178959626073912001428616048667571890625 : Int) * 49705907945715789306586900715237995612793598327039371528404889373715835329 = (497868248698888676170265624857178959626073912001428616048667571890625 : Int) * 49705907945715789306586900715237995612793598327039371528404889373715835329 := rfl
  have hBridge19 : (q11EdgeS001G029082F04LogP2 * (q11EdgeS001G029082F04LogY ^ 2)) = q11EdgeS001G029082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 2 q11EdgeS001G029082F04LogP2 q11EdgeS001G029082F04LogP3 q11EdgeS001G029082F04LogP2_exact hBridge19
theorem q11EdgeS001G029082F04LogP4_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F04LogP4 := by
  have hBridge1 : q11EdgeS001G029082F04LogP4 = N3.frac (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625) (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761) := rfl
  have hBridge2 : q11EdgeS001G029082F04LogP3 = N3.frac (497868248698888676170265624857178959626073912001428616048667571890625) (49705907945715789306586900715237995612793598327039371528404889373715835329) := rfl
  have hBridge3 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt4 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge8 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge10 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge9.trans hBridge8
  have hInt11 : (49705907945715789306586900715237995612793598327039371528404889373715835329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (497868248698888676170265624857178959626073912001428616048667571890625 : Int) * (79257093770638941705025 : Int) * (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 : Int) = (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625 : Int) * 49705907945715789306586900715237995612793598327039371528404889373715835329 * 3676794328133659034342209 := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogP3 * (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625) (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625 : Int) * 182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 = (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625 : Int) * 182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 := rfl
  have hBridge19 : (q11EdgeS001G029082F04LogP3 * (q11EdgeS001G029082F04LogY ^ 2)) = q11EdgeS001G029082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 3 q11EdgeS001G029082F04LogP3 q11EdgeS001G029082F04LogP4 q11EdgeS001G029082F04LogP3_exact hBridge19
theorem q11EdgeS001G029082F04LogP5_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F04LogP5 := by
  have hBridge1 : q11EdgeS001G029082F04LogP5 = N3.frac (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625) (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049) := rfl
  have hBridge2 : q11EdgeS001G029082F04LogP4 = N3.frac (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625) (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761) := rfl
  have hBridge3 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt4 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge8 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge10 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge9.trans hBridge8
  have hInt11 : (182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39459590472551609089719385783687970266308177127022995497911437239067443545669472700312890625 : Int) * (79257093770638941705025 : Int) * (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 : Int) = (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625 : Int) * 182758400409541589679628875478347594968678802844131759902758371105097372987380846240267134478101761 * 3676794328133659034342209 := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogP4 * (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625) (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625 : Int) * 671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 = (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625 : Int) * 671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 := rfl
  have hBridge19 : (q11EdgeS001G029082F04LogP4 * (q11EdgeS001G029082F04LogY ^ 2)) = q11EdgeS001G029082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 4 q11EdgeS001G029082F04LogP4 q11EdgeS001G029082F04LogP5 q11EdgeS001G029082F04LogP4_exact hBridge19
theorem q11EdgeS001G029082F04LogP6_exact : (q11EdgeS001G029082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F04LogP6 := by
  have hBridge1 : q11EdgeS001G029082F04LogP6 = N3.frac (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625) (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241) := rfl
  have hBridge2 : q11EdgeS001G029082F04LogP5 = N3.frac (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625) (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049) := rfl
  have hBridge3 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hInt4 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge8 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge10 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge9.trans hBridge8
  have hInt11 : (671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3127452462234033870804394072618654988369184403828767205129894399158056712989284706155191864947609515436923837890625 : Int) * (79257093770638941705025 : Int) * (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 : Int) = (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625 : Int) * 671965050044582705330828889208959106830897905259440644066179518473551216129586177798989610265113044158938359351575599530049 * 3676794328133659034342209 := rfl
  have hBridge15 : (q11EdgeS001G029082F04LogP5 * (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625) (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625 : Int) * 2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 = (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625 : Int) * 2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 := rfl
  have hBridge19 : (q11EdgeS001G029082F04LogP5 * (q11EdgeS001G029082F04LogY ^ 2)) = q11EdgeS001G029082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04LogY ^ 2) 5 q11EdgeS001G029082F04LogP5 q11EdgeS001G029082F04LogP6 q11EdgeS001G029082F04LogP5_exact hBridge19
def q11EdgeS001G029082F04LogPositive : QI := ⟨((4247529987293 : Rat) / 1099511627776), ((2123764993681 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082F04LogPositive_exact : logPos q11EdgeS001G029082F04LogArgument q11EdgeS001G029082F04LogK = q11EdgeS001G029082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082F04LogArgument q11EdgeS001G029082F04LogK q11EdgeS001G029082F04LogDown q11EdgeS001G029082F04LogUp q11EdgeS001G029082F04LogY q11EdgeS001G029082F04LogH0 q11EdgeS001G029082F04LogP6 q11EdgeS001G029082F04LogPositive
    q11EdgeS001G029082F04LogDown_exact q11EdgeS001G029082F04LogUp_exact q11EdgeS001G029082F04LogY_exact q11EdgeS001G029082F04LogH0_exact q11EdgeS001G029082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04LogDown = N3.frac (817985263521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082F04LogUp = N3.frac (408992631761) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082F04LogY = N3.frac (-281526364255) (1917496891297) := rfl
  have hBridge7 : q11EdgeS001G029082F04LogH0 = N3.frac (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732) (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957) := rfl
  have hBridge8 : q11EdgeS001G029082F04LogP6 = N3.frac (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625) (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817985263521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817985263520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917496891297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917496891296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281526364255 : Int) * 1 < (0 : Int) * 1917496891297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281526364254 rfl
  have hBridge16 : q11EdgeS001G029082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082F04LogY) = N3.frac (281526364255) (1917496891297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281526364255) (1917496891297))
  have hInt18 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281526364255 : Int) * (469061745245049704897621274196081837473415133959580819255049467755414953473831774400755686163272466821014249627034959401732732 : Int) * (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) = (-132053247749943877456587984322363367670330377881934570168708374207354827440347841730540129650063907897065259529046141876151345987188294660 : Int) * 1917496891297 * 465671779680895814794264420221808661033812248344792366337862406302170992777803221214699799913723339602144283030641890474323957 := rfl
  have hBridge22 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0) = N3.frac (-132053247749943877456587984322363367670330377881934570168708374207354827440347841730540129650063907897065259529046141876151345987188294660) (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132053247749943877456587984322363367670330377881934570168708374207354827440347841730540129650063907897065259529046141876151345987188294660 : Int) * (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) = (-264106495499887754913175968644726735340660755763869140337416748414709654880695683461080259300127815794130519058092283752302691974376589320 : Int) * 1 * 892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) = N3.frac (-264106495499887754913175968644726735340660755763869140337416748414709654880695683461080259300127815794130519058092283752302691974376589320) (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4737516012825649378931615689862911908500232978314433191568754653611736573232058274298239223420750114943588982197364107821464879660211584632365384931564736588577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281526364255 : Int) * (247872793062498465992304374363564287981475674757568977627631856080457408606365961641631958447199817904774170296136726803729152636962890625 : Int) * (4737516012825649378931615689862911908500232978314433191568754653611736573232058274298239223420750114943588982197364107821464879660211584632365384931564736588577 : Int) = (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * 1917496891297 * 2470677284707972037787960092520373093539311594916822030914290807280475639357767808453245718618552970844884019087796035520346226788572537652244538241 := rfl
  have hBridge32 : ((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) = N3.frac (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375) (4737516012825649378931615689862911908500232978314433191568754653611736573232058274298239223420750114943588982197364107821464879660211584632365384931564736588577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917496891297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281526364255 : Int) * (-281526364255 : Int) * (3676794328133659034342209 : Int) = (79257093770638941705025 : Int) * 1917496891297 * 1917496891297 := rfl
  have hBridge37 : (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) = N3.frac (79257093770638941705025) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082F04LogY ^ 2) = (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogY) := pow_two q11EdgeS001G029082F04LogY
  have hBridge39 : (q11EdgeS001G029082F04LogY ^ 2) = N3.frac (79257093770638941705025) (3676794328133659034342209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3676794328133659034342209 - (79257093770638941705025 : Int) * 1) * (3676794328133659034342209 : Int) = (3597537234363020092637184 : Int) * 1 * 3676794328133659034342209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2)) = N3.frac (3597537234363020092637184) (3676794328133659034342209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4737516012825649378931615689862911908500232978314433191568754653611736573232058274298239223420750114943588982197364107821464879660211584632365384931564736588577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3676794328133659034342209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4635393969176006194890379004602131450036110217955985496546944197745038215558208797203187584537189325195744267755375503121008003098049433662071447673987506634752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3597537234363020092637184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * 3676794328133659034342209 * (4635393969176006194890379004602131450036110217955985496546944197745038215558208797203187584537189325195744267755375503121008003098049433662071447673987506634752 : Int) = (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * 4737516012825649378931615689862911908500232978314433191568754653611736573232058274298239223420750114943588982197364107821464879660211584632365384931564736588577 * (3597537234363020092637184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))) = N3.frac (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375) (4635393969176006194890379004602131450036110217955985496546944197745038215558208797203187584537189325195744267755375503121008003098049433662071447673987506634752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4635393969176006194890379004602131450036110217955985496546944197745038215558208797203187584537189325195744267755375503121008003098049433662071447673987506634752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * (2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 : Int) = (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * 1 * 4635393969176006194890379004602131450036110217955985496546944197745038215558208797203187584537189325195744267755375503121008003098049433662071447673987506634752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2)))) = N3.frac (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375) (2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G029082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G029082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408992631761 : Int) * 1099511627776 - (817985263521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082F04LogUp - q11EdgeS001G029082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817985263521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817985263521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817985263521 : Int) = (1 : Int) * 1099511627776 * (817985263521 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082F04LogUp - q11EdgeS001G029082F04LogDown) / q11EdgeS001G029082F04LogDown) = N3.frac (1) (817985263521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-264106495499887754913175968644726735340660755763869140337416748414709654880695683461080259300127815794130519058092283752302691974376589320 : Int) * 2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 - (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * 892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229) * (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) = (-158355491915782410689355278007148820069070056265074260274961941419844614932162433320249864194310377632901037462851353649548231555007556764947246145581282322978105 : Int) * 892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 * 2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) = N3.frac (-158355491915782410689355278007148820069070056265074260274961941419844614932162433320249864194310377632901037462851353649548231555007556764947246145581282322978105) (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-158355491915782410689355278007148820069070056265074260274961941419844614932162433320249864194310377632901037462851353649548231555007556764947246145581282322978105 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856) * (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 : Int) = (986223515808024902252309455721523810977499881931218239056196882281275792545793273280706377787029992686145463810885945070006231371216345910705358327552595343365913302371475452531 : Int) * 535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogK : Rat) * L2.lo)) = N3.frac (986223515808024902252309455721523810977499881931218239056196882281275792545793273280706377787029992686145463810885945070006231371216345910705358327552595343365913302371475452531) (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-264106495499887754913175968644726735340660755763869140337416748414709654880695683461080259300127815794130519058092283752302691974376589320 : Int) * 2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 + (69782726228617180117328211323906683538382639504221272813884631667948589002329155628955436506455400120229123970305589369430075317636108523011474609375 : Int) * 892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229) * (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) = (-158355491883542791171734140792943186437425168470341480824011713379829915101570185201173794293732965966918642607305498375267049266330861968199364007949981053446855 : Int) * 892924189902859215528139887401132170735085004405901496251787552472536819873565915343979666533652412495624671506516734778979344345191902229 * 2317696984588003097445189502301065725018055108977992748273472098872519107779104398601593792268594662597872133877687751560504001549024716831035723836993753317376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) = N3.frac (-158355491883542791171734140792943186437425168470341480824011713379829915101570185201173794293732965966918642607305498375267049266330861968199364007949981053446855) (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817985263521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-158355491883542791171734140792943186437425168470341480824011713379829915101570185201173794293732965966918642607305498375267049266330861968199364007949981053446855 : Int) * 817985263521 + (1 : Int) * 535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856) * (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) = (-158355491882888270818720368206688581435338600345467978381566339455853570505190975886270274983003972301510468050275062585236332265498448601206788561777379964971719 : Int) * 535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 * 817985263521 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogUp - q11EdgeS001G029082F04LogDown) / q11EdgeS001G029082F04LogDown)) = N3.frac (-158355491882888270818720368206688581435338600345467978381566339455853570505190975886270274983003972301510468050275062585236332265498448601206788561777379964971719) (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-158355491882888270818720368206688581435338600345467978381566339455853570505190975886270274983003972301510468050275062585236332265498448601206788561777379964971719 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856) * (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 : Int) = (986223515823710050431290873292162091334283981781775356035924926002014462120568248944376393453366168618005614342969725009024743175350516150823058966300216219456059135023602404749 : Int) * 535388003439828715509838775031546182479170730173916324851172054839551913896973116076968166014045367060108462925745870610476424357824709587969252206345557016313856 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogUp - q11EdgeS001G029082F04LogDown) / q11EdgeS001G029082F04LogDown)) + ((q11EdgeS001G029082F04LogK : Rat) * L2.hi)) = N3.frac (986223515823710050431290873292162091334283981781775356035924926002014462120568248944376393453366168618005614342969725009024743175350516150823058966300216219456059135023602404749) (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247529987293 : Int) * 255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 ≤ (986223515808024902252309455721523810977499881931218239056196882281275792545793273280706377787029992686145463810885945070006231371216345910705358327552595343365913302371475452531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231219923565589490203093027931348279245180728575543692339219912906780921468159267760523949259320290962340806955782657505502171401422344871089541161761538779352655843186029101056 rfl
  have hInt115 : (986223515808024902252309455721523810977499881931218239056196882281275792545793273280706377787029992686145463810885945070006231371216345910705358327552595343365913302371475452531 : Int) * 1099511627776 < ((4247529987293 : Int)+1) * 255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24072970530703346706124222430831563932219254913452968299194496177325482787218080222344324482423448671271092861562899998425261783117788408696212186753760548647344156813970898943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogK : Rat) * L2.lo))) = N3.frac (4247529987293) 1099511627776 := root129_rdn_cert (4247529987293 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247529987362 : Int)-1) * 255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 < (986223515823710050431290873292162091334283981781775356035924926002014462120568248944376393453366168618005614342969725009024743175350516150823058966300216219456059135023602404749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117305931197297203124783101688250614462955882166200914112510248456984672975104436342191419695413766996561013333502676799068721867603088985329880979916627447915652225000982708223 rfl
  have hInt119 : (986223515823710050431290873292162091334283981781775356035924926002014462120568248944376393453366168618005614342969725009024743175350516150823058966300216219456059135023602404749 : Int) * 1099511627776 ≤ (4247529987362 : Int) * 255292894096292836909217250362179843177399983488996660638414409084106404255377347982868273741743739633611899817345557503927433184540133279785753348515299328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137986962898995633784434148673929228714444101322795746525904160627121731280272911640676854046329972637050886483842880704858711316937044294455872368598671880084347774999017291776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogUp - q11EdgeS001G029082F04LogDown) / q11EdgeS001G029082F04LogDown)) + ((q11EdgeS001G029082F04LogK : Rat) * L2.hi))) = N3.frac (4247529987362) 1099511627776 := root129_rup_cert (4247529987362 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082F04LogPositive.lo = N3.frac (4247529987293) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G029082F04LogPositive.hi = N3.frac (2123764993681) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247529987293 : Int) * 1099511627776 = (4247529987293 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogK : Rat) * L2.lo))) = q11EdgeS001G029082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247529987362 : Int) * 549755813888 = (2123764993681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082F04LogY * q11EdgeS001G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F04LogY) * q11EdgeS001G029082F04LogP6) / ((1 : Rat) - (q11EdgeS001G029082F04LogY ^ 2))))) + ((q11EdgeS001G029082F04LogUp - q11EdgeS001G029082F04LogDown) / q11EdgeS001G029082F04LogDown)) + ((q11EdgeS001G029082F04LogK : Rat) * L2.hi))) = q11EdgeS001G029082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082F04LogValue : QI := ⟨((4247529987293 : Rat) / 1099511627776), ((2123764993681 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082F04LogValue_exact : logI q11EdgeS001G029082F04LogArgument = q11EdgeS001G029082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082F04LogArgument q11EdgeS001G029082F04LogK q11EdgeS001G029082F04LogPositive q11EdgeS001G029082F04LogValue q11EdgeS001G029082F04LogK_exact q11EdgeS001G029082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04LogArgument = N3.frac (7481952189178130529610151285155185630121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (7481952189178130529610151285155185630121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7481952189178130529610151285155185630120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F04LogPositive.lo = N3.frac (4247529987293) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082F04LogPositive.hi = N3.frac (2123764993681) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G029082F04LogValue.lo = N3.frac (4247529987293) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082F04LogValue.hi = N3.frac (2123764993681) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247529987293 : Int) * 1099511627776 = (4247529987293 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082F04LogPositive.lo = q11EdgeS001G029082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123764993681 : Int) * 549755813888 = (2123764993681 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G029082F04LogPositive.hi = q11EdgeS001G029082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082F04AtanMagnitude : Rat := ((86484793248956334989 : Rat) / 1527326377500000000)
def q11EdgeS001G029082F04AtanReduced : Rat := ((1527326377500000000 : Rat) / 86484793248956334989)
def q11EdgeS001G029082F04AtanRatio : Rat := ((1527326377500000000 : Rat) / 86484793248956334989)
def q11EdgeS001G029082F04AtanDown : Rat := ((19417438007 : Rat) / 1099511627776)
def q11EdgeS001G029082F04AtanUp : Rat := ((2427179751 : Rat) / 137438953472)
def q11EdgeS001G029082F04AtanIndex : Nat := 0
theorem q11EdgeS001G029082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082F04AtanArgument = q11EdgeS001G029082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082F04AtanArgument = N3.frac (86484793248956334989) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (86484793248956334989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86484793248956334989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082F04AtanMagnitude = N3.frac (86484793248956334989) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86484793248956334989 : Int) * 1527326377500000000 = (86484793248956334989 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082F04AtanArgument = q11EdgeS001G029082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082F04AtanMagnitude = q11EdgeS001G029082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G029082F04AtanMagnitude = N3.frac (86484793248956334989) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (86484793248956334989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84957466871456334988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (86484793248956334989 : Int) = (1527326377500000000 : Int) * 1 * (86484793248956334989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082F04AtanMagnitude) = N3.frac (1527326377500000000) (86484793248956334989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082F04AtanReduced = N3.frac (1527326377500000000) (86484793248956334989) := rfl
  have hInt14 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 86484793248956334989 = (1527326377500000000 : Int) * 86484793248956334989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082F04AtanMagnitude) = q11EdgeS001G029082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082F04AtanIndex_exact : atIdx q11EdgeS001G029082F04AtanReduced = q11EdgeS001G029082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G029082F04AtanReduced = N3.frac (1527326377500000000) (86484793248956334989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (86484793248956334989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86484793248956334988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527326377500000000 : Int) * 8 < (1 : Int) * 86484793248956334989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74266182228956334988 rfl
  have hBridge13 : q11EdgeS001G029082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082F04AtanIndex]
theorem q11EdgeS001G029082F04AtanRatio_exact : (q11EdgeS001G029082F04AtanReduced - (q11EdgeS001G029082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082F04AtanReduced * ((q11EdgeS001G029082F04AtanIndex : Rat) / 4)) = q11EdgeS001G029082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G029082F04AtanReduced = N3.frac (1527326377500000000) (86484793248956334989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 1 - (0 : Int) * 86484793248956334989) * (86484793248956334989 : Int) = (1527326377500000000 : Int) * 86484793248956334989 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082F04AtanReduced - ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527326377500000000) (86484793248956334989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86484793248956334989 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082F04AtanReduced * ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082F04AtanReduced * ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527326377500000000 : Int) * 1 * (86484793248956334989 : Int) = (1527326377500000000 : Int) * 86484793248956334989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F04AtanReduced - ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F04AtanReduced * ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527326377500000000) (86484793248956334989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082F04AtanRatio = N3.frac (1527326377500000000) (86484793248956334989) := rfl
  have hInt35 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (86484793248956334989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527326377500000000 : Int) * 86484793248956334989 = (1527326377500000000 : Int) * 86484793248956334989 := rfl
  have hBridge38 : ((q11EdgeS001G029082F04AtanReduced - ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F04AtanReduced * ((q11EdgeS001G029082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082F04AtanDown_exact : rdn q11EdgeS001G029082F04AtanRatio = q11EdgeS001G029082F04AtanDown := by
  have hBridge1 : q11EdgeS001G029082F04AtanRatio = N3.frac (1527326377500000000) (86484793248956334989) := rfl
  have hInt2 : 0 < (86484793248956334989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19417438007 : Int) * 86484793248956334989 ≤ (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10424709341167473077 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 < ((19417438007 : Int)+1) * 86484793248956334989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76060083907788861911 rfl
  have hBridge5 : (rdn q11EdgeS001G029082F04AtanRatio) = N3.frac (19417438007) 1099511627776 := root129_rdn_cert (19417438007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19417438007 : Int) * 1099511627776 = (19417438007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082F04AtanRatio) = q11EdgeS001G029082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082F04AtanUp_exact : rup q11EdgeS001G029082F04AtanRatio = q11EdgeS001G029082F04AtanUp := by
  have hBridge1 : q11EdgeS001G029082F04AtanRatio = N3.frac (1527326377500000000) (86484793248956334989) := rfl
  have hInt2 : 0 < (86484793248956334989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19417438008 : Int)-1) * 86484793248956334989 < (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10424709341167473076 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 ≤ (19417438008 : Int) * 86484793248956334989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76060083907788861912 rfl
  have hBridge5 : (rup q11EdgeS001G029082F04AtanRatio) = N3.frac (19417438008) 1099511627776 := root129_rup_cert (19417438008 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F04AtanUp = N3.frac (2427179751) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19417438008 : Int) * 137438953472 = (2427179751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082F04AtanRatio) = q11EdgeS001G029082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082F04AtanH0 : Rat := ((813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G029082F04AtanH1 : Rat := ((224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G029082F04AtanH2 : Rat := ((111286574292481280786968503907638878922285691387763524623305894353843440383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G029082F04AtanH3 : Rat := ((13150324882656049513318170410282898158158185964349 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G029082F04AtanH4 : Rat := ((1208617334879283611689045 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G029082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F04AtanP1 : Rat := ((377036898755688132049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082F04AtanP2 : Rat := ((142156823023307022897403240923706860938401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082F04AtanP3 : Rat := ((53598367689668885663355051136983016415886833183483654942913649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082F04AtanP4 : Rat := ((20208562332079833657909416675575584432104618799303165989579360583154483142316436801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082F04AtanP5 : Rat := ((7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082F04AtanP6 : Rat := ((2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082F04AtanH6_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 6 0 = q11EdgeS001G029082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082F04AtanH5_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 5 1 = q11EdgeS001G029082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-377036898755688132049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH6)) = q11EdgeS001G029082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F04AtanDown ^ 2) 5 0 q11EdgeS001G029082F04AtanH6 q11EdgeS001G029082F04AtanH5 q11EdgeS001G029082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_76ae37f309dc2aff : q11EdgeS001G029082F04AtanH4 = N3.frac (1208617334879283611689045) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanH4_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 4 2 = q11EdgeS001G029082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH4 = N3.frac (1208617334879283611689045) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76ae37f309dc2aff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-377036898755688132049 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-34276081705062557459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH5) = N3.frac (-34276081705062557459) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-34276081705062557459 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208617334879283611689045 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH5)) = N3.frac (1208617334879283611689045) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208617334879283611689045 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208617334879283611689045 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH5)) = q11EdgeS001G029082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F04AtanDown ^ 2) 4 1 q11EdgeS001G029082F04AtanH5 q11EdgeS001G029082F04AtanH4 q11EdgeS001G029082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb5b544e10a31470 : q11EdgeS001G029082F04AtanH3 = N3.frac (13150324882656049513318170410282898158158185964349) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanH3_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 3 3 = q11EdgeS001G029082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH3 = N3.frac (13150324882656049513318170410282898158158185964349) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb5b544e10a31470
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F04AtanH4 = N3.frac (1208617334879283611689045) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76ae37f309dc2aff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-377036898755688132049 : Int) * (1208617334879283611689045 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-455693331725250073570440594807002677886703205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH4) = N3.frac (-455693331725250073570440594807002677886703205) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-455693331725250073570440594807002677886703205 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13150324882656049513318170410282898158158185964349 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH4)) = N3.frac (13150324882656049513318170410282898158158185964349) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13150324882656049513318170410282898158158185964349 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13150324882656049513318170410282898158158185964349 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH4)) = q11EdgeS001G029082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F04AtanDown ^ 2) 3 2 q11EdgeS001G029082F04AtanH4 q11EdgeS001G029082F04AtanH3 q11EdgeS001G029082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b3d89e80cc0557c : q11EdgeS001G029082F04AtanH2 = N3.frac (111286574292481280786968503907638878922285691387763524623305894353843440383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanH2_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 2 4 = q11EdgeS001G029082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH2 = N3.frac (111286574292481280786968503907638878922285691387763524623305894353843440383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b3d89e80cc0557c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F04AtanH3 = N3.frac (13150324882656049513318170410282898158158185964349) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb5b544e10a31470
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-377036898755688132049 : Int) * (13150324882656049513318170410282898158158185964349 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-4958157711386395355847727832997514969158823080093947671059265518321101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH3) = N3.frac (-4958157711386395355847727832997514969158823080093947671059265518321101) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-4958157711386395355847727832997514969158823080093947671059265518321101 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111286574292481280786968503907638878922285691387763524623305894353843440383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH3)) = N3.frac (111286574292481280786968503907638878922285691387763524623305894353843440383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111286574292481280786968503907638878922285691387763524623305894353843440383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111286574292481280786968503907638878922285691387763524623305894353843440383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH3)) = q11EdgeS001G029082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F04AtanDown ^ 2) 2 3 q11EdgeS001G029082F04AtanH3 q11EdgeS001G029082F04AtanH2 q11EdgeS001G029082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23279b2282c485aa : q11EdgeS001G029082F04AtanH1 = N3.frac (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanH1_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 1 5 = q11EdgeS001G029082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH1 = N3.frac (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23279b2282c485aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F04AtanH2 = N3.frac (111286574292481280786968503907638878922285691387763524623305894353843440383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b3d89e80cc0557c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-377036898755688132049 : Int) * (111286574292481280786968503907638878922285691387763524623305894353843440383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-41959144844381630280203046400240342832415961785458226843857377370611292815041537240820963134767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH2) = N3.frac (-41959144844381630280203046400240342832415961785458226843857377370611292815041537240820963134767) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-41959144844381630280203046400240342832415961785458226843857377370611292815041537240820963134767 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH2)) = N3.frac (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH2)) = q11EdgeS001G029082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F04AtanDown ^ 2) 1 4 q11EdgeS001G029082F04AtanH2 q11EdgeS001G029082F04AtanH1 q11EdgeS001G029082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf80fc71d0bd3f26 : q11EdgeS001G029082F04AtanH0 = N3.frac (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanH0_exact : hsum (-q11EdgeS001G029082F04AtanDown ^ 2) 0 6 = q11EdgeS001G029082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge8 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (-377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F04AtanH0 = N3.frac (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf80fc71d0bd3f26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F04AtanH1 = N3.frac (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23279b2282c485aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-377036898755688132049 : Int) * (224236679626851177021197076101402731690451558885663082617595511443962459914152216215170198165205713 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-84545502273780762855806246126808269922263681601338019966882794723605020137416091972997801229349989269475746362793195937 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH1) = N3.frac (-84545502273780762855806246126808269922263681601338019966882794723605020137416091972997801229349989269475746362793195937) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-84545502273780762855806246126808269922263681601338019966882794723605020137416091972997801229349989269475746362793195937 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH1)) = N3.frac (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F04AtanDown ^ 2)) * q11EdgeS001G029082F04AtanH1)) = q11EdgeS001G029082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F04AtanDown ^ 2) 0 5 q11EdgeS001G029082F04AtanH1 q11EdgeS001G029082F04AtanH0 q11EdgeS001G029082F04AtanH1_exact hBridge33
theorem q11EdgeS001G029082F04AtanP0_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56660a8ea118cd52 : q11EdgeS001G029082F04AtanP1 = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanP1_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP1 = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56660a8ea118cd52
  have hBridge2 : q11EdgeS001G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge10 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (377036898755688132049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04AtanP0 * (q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377036898755688132049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (377036898755688132049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F04AtanP0 * (q11EdgeS001G029082F04AtanDown ^ 2)) = q11EdgeS001G029082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04AtanDown ^ 2) 0 q11EdgeS001G029082F04AtanP0 q11EdgeS001G029082F04AtanP1 q11EdgeS001G029082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_157a369752eb88c7 : q11EdgeS001G029082F04AtanP2 = N3.frac (142156823023307022897403240923706860938401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanP2_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP2 = N3.frac (142156823023307022897403240923706860938401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_157a369752eb88c7
  have hBridge2 : q11EdgeS001G029082F04AtanP1 = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56660a8ea118cd52
  have hBridge3 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge10 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377036898755688132049 : Int) * (377036898755688132049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142156823023307022897403240923706860938401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04AtanP1 * (q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (142156823023307022897403240923706860938401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142156823023307022897403240923706860938401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142156823023307022897403240923706860938401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F04AtanP1 * (q11EdgeS001G029082F04AtanDown ^ 2)) = q11EdgeS001G029082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04AtanDown ^ 2) 1 q11EdgeS001G029082F04AtanP1 q11EdgeS001G029082F04AtanP2 q11EdgeS001G029082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dbbba362e9b212b9 : q11EdgeS001G029082F04AtanP3 = N3.frac (53598367689668885663355051136983016415886833183483654942913649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanP3_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP3 = N3.frac (53598367689668885663355051136983016415886833183483654942913649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dbbba362e9b212b9
  have hBridge2 : q11EdgeS001G029082F04AtanP2 = N3.frac (142156823023307022897403240923706860938401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_157a369752eb88c7
  have hBridge3 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge10 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142156823023307022897403240923706860938401 : Int) * (377036898755688132049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53598367689668885663355051136983016415886833183483654942913649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04AtanP2 * (q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (53598367689668885663355051136983016415886833183483654942913649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53598367689668885663355051136983016415886833183483654942913649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53598367689668885663355051136983016415886833183483654942913649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F04AtanP2 * (q11EdgeS001G029082F04AtanDown ^ 2)) = q11EdgeS001G029082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04AtanDown ^ 2) 2 q11EdgeS001G029082F04AtanP2 q11EdgeS001G029082F04AtanP3 q11EdgeS001G029082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e2259e7b9159ae6 : q11EdgeS001G029082F04AtanP4 = N3.frac (20208562332079833657909416675575584432104618799303165989579360583154483142316436801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanP4_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP4 = N3.frac (20208562332079833657909416675575584432104618799303165989579360583154483142316436801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e2259e7b9159ae6
  have hBridge2 : q11EdgeS001G029082F04AtanP3 = N3.frac (53598367689668885663355051136983016415886833183483654942913649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dbbba362e9b212b9
  have hBridge3 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge10 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53598367689668885663355051136983016415886833183483654942913649 : Int) * (377036898755688132049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20208562332079833657909416675575584432104618799303165989579360583154483142316436801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04AtanP3 * (q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (20208562332079833657909416675575584432104618799303165989579360583154483142316436801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20208562332079833657909416675575584432104618799303165989579360583154483142316436801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20208562332079833657909416675575584432104618799303165989579360583154483142316436801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F04AtanP3 * (q11EdgeS001G029082F04AtanDown ^ 2)) = q11EdgeS001G029082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04AtanDown ^ 2) 3 q11EdgeS001G029082F04AtanP3 q11EdgeS001G029082F04AtanP4 q11EdgeS001G029082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_855b7e3ce72bd3c0 : q11EdgeS001G029082F04AtanP5 = N3.frac (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanP5_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP5 = N3.frac (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_855b7e3ce72bd3c0
  have hBridge2 : q11EdgeS001G029082F04AtanP4 = N3.frac (20208562332079833657909416675575584432104618799303165989579360583154483142316436801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e2259e7b9159ae6
  have hBridge3 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge10 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20208562332079833657909416675575584432104618799303165989579360583154483142316436801 : Int) * (377036898755688132049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04AtanP4 * (q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F04AtanP4 * (q11EdgeS001G029082F04AtanDown ^ 2)) = q11EdgeS001G029082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04AtanDown ^ 2) 4 q11EdgeS001G029082F04AtanP4 q11EdgeS001G029082F04AtanP5 q11EdgeS001G029082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_773bc2f10d651d56 : q11EdgeS001G029082F04AtanP6 = N3.frac (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanP6_exact : (q11EdgeS001G029082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G029082F04AtanP6 = N3.frac (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_773bc2f10d651d56
  have hBridge2 : q11EdgeS001G029082F04AtanP5 = N3.frac (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_855b7e3ce72bd3c0
  have hBridge3 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19417438007 : Int) * (19417438007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (377036898755688132049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F04AtanDown ^ 2) = (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanDown) := pow_two q11EdgeS001G029082F04AtanDown
  have hBridge10 : (q11EdgeS001G029082F04AtanDown ^ 2) = N3.frac (377036898755688132049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7619373669998397090859352354436696680830741924970374112480721168613050977100112567679251251017251135249 : Int) * (377036898755688132049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F04AtanP5 * (q11EdgeS001G029082F04AtanDown ^ 2)) = N3.frac (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F04AtanP5 * (q11EdgeS001G029082F04AtanDown ^ 2)) = q11EdgeS001G029082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F04AtanDown ^ 2) 5 q11EdgeS001G029082F04AtanP5 q11EdgeS001G029082F04AtanP6 q11EdgeS001G029082F04AtanP5_exact hBridge19
def q11EdgeS001G029082F04AtanSeries : QI := ⟨((248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Rat) / (4095 * 2 ^ 520)), ((248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G029082F04AtanShifted : QI := ⟨((248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Rat) / (4095 * 2 ^ 520)), ((248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G029082F04AtanPositive : QI := ⟨((416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687 : Rat) / (78105926513671875 * 2 ^ 520)), ((416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G029082F04AtanValue : QI := ⟨((853846703207 : Rat) / 549755813888), ((106730837901 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_9b6b8826c6152655 : q11EdgeS001G029082F04AtanSeries.lo = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ef95737282b5199 : q11EdgeS001G029082F04AtanSeries.hi = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanSeries_exact : atser q11EdgeS001G029082F04AtanRatio = q11EdgeS001G029082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082F04AtanRatio q11EdgeS001G029082F04AtanDown q11EdgeS001G029082F04AtanUp q11EdgeS001G029082F04AtanH0 q11EdgeS001G029082F04AtanP6 q11EdgeS001G029082F04AtanSeries
    q11EdgeS001G029082F04AtanDown_exact q11EdgeS001G029082F04AtanUp_exact q11EdgeS001G029082F04AtanH0_exact q11EdgeS001G029082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04AtanDown = N3.frac (19417438007) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082F04AtanUp = N3.frac (2427179751) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G029082F04AtanH0 = N3.frac (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf80fc71d0bd3f26
  have hBridge7 : q11EdgeS001G029082F04AtanP6 = N3.frac (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_773bc2f10d651d56
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19417438007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19417438007 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (19417438007 : Int) * (813324166095102424978758732934821932143935061059604068521690814515580395915167560216365288482014066913040023425052667217503 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (15792671574746622603340415988571774038988819649158621732484911525677618073307282131518712495966179278785904514765787976405865687836521 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanH0) = N3.frac (15792671574746622603340415988571774038988819649158621732484911525677618073307282131518712495966179278785904514765787976405865687836521) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19417438007 : Int) * (2872785018996941560174256816421468366813496490784360308084886716942062100155304338936198291783326181377434339073041470495201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) = N3.frac (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) / (13 : Rat)) = N3.frac (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((15792671574746622603340415988571774038988819649158621732484911525677618073307282131518712495966179278785904514765787976405865687836521 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanH0) - ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) / (13 : Rat))) = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((15792671574746622603340415988571774038988819649158621732484911525677618073307282131518712495966179278785904514765787976405865687836521 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (55782125013811430067285491850161041596512604240717363087389708719840247440509847073511746658962033603156369147663800598280685008504407 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (248198189556267822880070110496920662299562851110335773992630597172264984427165760809017148019902513468425064864292549564504240008431731926104333059862540586253 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanH0) + ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) / (13 : Rat))) = N3.frac (248198189556267822880070110496920662299562851110335773992630597172264984427165760809017148019902513468425064864292549564504240008431731926104333059862540586253) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2427179751 : Int) * 1099511627776 - (19417438007 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082F04AtanUp - q11EdgeS001G029082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((248198189556267822880070110496920662299562851110335773992630597172264984427165760809017148019902513468425064864292549564504240008431731926104333059862540586253 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanH0) + ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F04AtanUp - q11EdgeS001G029082F04AtanDown)) = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082F04AtanSeries.lo = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b6b8826c6152655
  have hBridge52 : q11EdgeS001G029082F04AtanSeries.hi = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef95737282b5199
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanH0) - ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) / (13 : Rat))) = q11EdgeS001G029082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanH0) + ((q11EdgeS001G029082F04AtanDown * q11EdgeS001G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F04AtanUp - q11EdgeS001G029082F04AtanDown)) = q11EdgeS001G029082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80fa6c671b932980 : q11EdgeS001G029082F04AtanShifted.lo = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56b11d0deb82efb5 : q11EdgeS001G029082F04AtanShifted.hi = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanShifted_exact : atanS q11EdgeS001G029082F04AtanReduced = q11EdgeS001G029082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082F04AtanReduced q11EdgeS001G029082F04AtanRatio q11EdgeS001G029082F04AtanIndex q11EdgeS001G029082F04AtanSeries q11EdgeS001G029082F04AtanShifted
    q11EdgeS001G029082F04AtanIndex_exact q11EdgeS001G029082F04AtanRatio_exact q11EdgeS001G029082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04AtanSeries.lo = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b6b8826c6152655
  have hBridge5 : q11EdgeS001G029082F04AtanSeries.hi = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef95737282b5199
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082F04AtanSeries.lo) = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082F04AtanSeries.hi) = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082F04AtanShifted.lo = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80fa6c671b932980
  have hBridge17 : q11EdgeS001G029082F04AtanShifted.hi = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56b11d0deb82efb5
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082F04AtanSeries.lo) = q11EdgeS001G029082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082F04AtanSeries.hi) = q11EdgeS001G029082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_111722a8d9bd7ac6 : q11EdgeS001G029082F04AtanPositive.lo = N3.frac (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7ec7083f8bcacb5 : q11EdgeS001G029082F04AtanPositive.hi = N3.frac (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F04AtanPositive_exact : atanP q11EdgeS001G029082F04AtanMagnitude = q11EdgeS001G029082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082F04AtanMagnitude q11EdgeS001G029082F04AtanReduced q11EdgeS001G029082F04AtanShifted q11EdgeS001G029082F04AtanPositive
    q11EdgeS001G029082F04AtanReduced_exact q11EdgeS001G029082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04AtanMagnitude = N3.frac (86484793248956334989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (86484793248956334989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84957466871456334988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082F04AtanShifted.lo = N3.frac (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80fa6c671b932980
  have hBridge24 : q11EdgeS001G029082F04AtanShifted.hi = N3.frac (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56b11d0deb82efb5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (248198189569051383193614098684428302955565867132376283386843654035033232176831658079484088234295166960470064486192040847446400129188591386511018588191798856973 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F04AtanShifted.hi) = N3.frac (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (248198189556267822880034967758161961098620461250470172536424794231593332488420705292523648664014992264768752463897403483334251495868703731727416228307182809843 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F04AtanShifted.lo) = N3.frac (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082F04AtanPositive.lo = N3.frac (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_111722a8d9bd7ac6
  have hBridge46 : q11EdgeS001G029082F04AtanPositive.hi = N3.frac (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7ec7083f8bcacb5
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F04AtanShifted.hi) = q11EdgeS001G029082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F04AtanShifted.lo) = q11EdgeS001G029082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082F04AtanValue_exact : atanI q11EdgeS001G029082F04AtanArgument = q11EdgeS001G029082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082F04AtanArgument q11EdgeS001G029082F04AtanMagnitude q11EdgeS001G029082F04AtanPositive q11EdgeS001G029082F04AtanValue
    q11EdgeS001G029082F04AtanMagnitude_exact q11EdgeS001G029082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04AtanArgument = N3.frac (86484793248956334989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (86484793248956334989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86484793248956334989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F04AtanPositive.lo = N3.frac (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_111722a8d9bd7ac6
  have hBridge10 : q11EdgeS001G029082F04AtanPositive.hi = N3.frac (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7ec7083f8bcacb5
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1707693406414 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152651883183424455597070454521395177578318313953583391132500369590150989117753845837258698177620309111732399173330804348958059935838968110557337097158585803646613522703450112 rfl
  have hInt13 : (416381867560234720183812228868306193249825815520821829893601352024677097141471566221034120961234914533718743212660244358966298011221393084932450803570091332999637659125843687 : Int) * 1099511627776 < ((1707693406414 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115438807603269563557009781648785192988224669617343615126181193456922368807789000207681122383871241358925220256716365466696833375269045580510269312411308596353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G029082F04AtanPositive.lo) = N3.frac (1707693406414) 1099511627776 := root129_rdn_cert (1707693406414 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1707693406416 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152651884658005611338154466939714940490214629170145287574562620660389221370645588877220393167040466510501857919822932163485302217141394941637086390415618576898041201645584383 rfl
  have hInt17 : (416381867560478547248018495213747123784457022325335796910054421781922294224317001791758082560781607926077637872533563572274483962858473715023901279492327111582424726818224409 : Int) * 1099511627776 ≤ (1707693406416 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115438806128688407815925769230465430076328354400781718684118942386684136554897257167719427394451083960155761510224237652169591093966618749430520019154275823101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G029082F04AtanPositive.hi) = N3.frac (1707693406416) 1099511627776 := root129_rup_cert (1707693406416 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082F04AtanValue.lo = N3.frac (853846703207) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G029082F04AtanValue.hi = N3.frac (106730837901) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707693406414 : Int) * 549755813888 = (853846703207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082F04AtanPositive.lo) = q11EdgeS001G029082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707693406416 : Int) * 68719476736 = (106730837901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082F04AtanPositive.hi) = q11EdgeS001G029082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082F04 : EV := ⟨⟨((7274533767201 : Rat) / 1099511627776), ((454658360465 : Rat) / 68719476736)⟩, ⟨((4247529987293 : Rat) / 2199023255552), ((2123764993681 : Rat) / 1099511627776)⟩, ⟨((853846703207 : Rat) / 549755813888), ((106730837901 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G029082F04AtU_exact : edge q11EdgeS001G029082F04U q11EdgeS001G029082Y = q11EdgeS001G029082F04 := by
  refine q11Edge082_exact q11EdgeS001G029082F04U q11EdgeS001G029082Y q11EdgeS001G029082F04LogArgument q11EdgeS001G029082F04AtanArgument q11EdgeS001G029082F04LogValue q11EdgeS001G029082F04AtanValue q11EdgeS001G029082F04
    q11EdgeS001G029082F04LogArgument_exact q11EdgeS001G029082F04AtanArgument_exact q11EdgeS001G029082F04LogValue_exact q11EdgeS001G029082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F04U = N3.frac (86484793248956334989) (12535586291083805000) := rfl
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
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (86484793248956334989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86484793248956334989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082F04LogValue.lo = N3.frac (4247529987293) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082F04LogValue.hi = N3.frac (2123764993681) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247529987293 : Int) * (2199023255552 : Int) = (4247529987293 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) = N3.frac (4247529987293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123764993681 : Int) * (1099511627776 : Int) = (2123764993681 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) = N3.frac (2123764993681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082F04AtanValue.lo = N3.frac (853846703207) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G029082F04AtanValue.hi = N3.frac (106730837901) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247529987293 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048506731741 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048506731741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86484793248956334989 : Int) * (2048506731741 : Int) * (27566045776072129981563535360000 : Int) = (177164681163715642747533955185849 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) - (1 : Rat))) = N3.frac (177164681163715642747533955185849) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (853846703207 : Int) * (43071946525112703096193024 : Int) = (8150641200934155891515625 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.lo) = N3.frac (8150641200934155891515625) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((177164681163715642747533955185849 : Int) * 43071946525112703096193024 + (8150641200934155891515625 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (182381091532313502518103955185849 : Int) * 27566045776072129981563535360000 * 43071946525112703096193024 := rfl
  have hBridge57 : ((q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.lo)) = N3.frac (182381091532313502518103955185849) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123764993681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024253365905 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024253365905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (86484793248956334989 : Int) * (1024253365905 : Int) * (2756604577607212998156353536000 : Int) = (17716468116968309348171194230009 : Int) * 12535586291083805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) - (1 : Rat))) = N3.frac (17716468116968309348171194230009) (2756604577607212998156353536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5383993315639087887024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (106730837901 : Int) * (5383993315639087887024128 : Int) = (1018830150117962710171875 : Int) * 2507117258216761 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.hi) = N3.frac (1018830150117962710171875) (5383993315639087887024128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5383993315639087887024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17716468116968309348171194230009 : Int) * 5383993315639087887024128 + (1018830150117962710171875 : Int) * 2756604577607212998156353536000) * (2756604577607212998156353536000 : Int) = (18238109153828706255779194230009 : Int) * 2756604577607212998156353536000 * 5383993315639087887024128 := rfl
  have hBridge77 : ((q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.hi)) = N3.frac (18238109153828706255779194230009) (2756604577607212998156353536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7274533767201 : Int) * 27566045776072129981563535360000 ≤ (182381091532313502518103955185849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12463877336831117063818863181824 rfl
  have hInt80 : (182381091532313502518103955185849 : Int) * 1099511627776 < ((7274533767201 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15102168439241012917744672178175 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.lo))) = N3.frac (7274533767201) 1099511627776 := root129_rdn_cert (7274533767201 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2756604577607212998156353536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7274533767440 : Int)-1) * 2756604577607212998156353536000 < (18238109153828706255779194230009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974370548667005658373222825983 rfl
  have hInt84 : (18238109153828706255779194230009 : Int) * 1099511627776 ≤ (7274533767440 : Int) * 2756604577607212998156353536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782234028940207339783130710016 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.hi))) = N3.frac (7274533767440) 1099511627776 := root129_rup_cert (7274533767440 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082F04.g.lo = N3.frac (7274533767201) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7274533767201 : Int) * 1099511627776 = (7274533767201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.lo))) = q11EdgeS001G029082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082F04.g.hi = N3.frac (454658360465) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7274533767440 : Int) * 68719476736 = (454658360465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F04AtanValue.hi))) = q11EdgeS001G029082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082F04.l.lo = N3.frac (4247529987293) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247529987293 : Int) * 2199023255552 = (4247529987293 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.lo) = q11EdgeS001G029082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082F04.l.hi = N3.frac (2123764993681) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123764993681 : Int) * 1099511627776 = (2123764993681 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F04LogValue.hi) = q11EdgeS001G029082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082F04.a.lo = N3.frac (853846703207) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853846703207 : Int) * 549755813888 = (853846703207 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G029082F04AtanValue.lo = q11EdgeS001G029082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082F04.a.hi = N3.frac (106730837901) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106730837901 : Int) * 68719476736 = (106730837901 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G029082F04AtanValue.hi = q11EdgeS001G029082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082F04_exact : edge (q11EdgeS001G029082X + frequencyEdge 4) q11EdgeS001G029082Y = q11EdgeS001G029082F04 := by
  rw [q11EdgeS001G029082F04U_exact]
  exact q11EdgeS001G029082F04AtU_exact

end Li2Lean.P0.Q11Data
end
