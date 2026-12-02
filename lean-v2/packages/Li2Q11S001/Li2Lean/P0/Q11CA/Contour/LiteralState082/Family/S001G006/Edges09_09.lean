/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082F00U : Rat := ((14534226608977639692261 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082F00LogArgument : Rat := ((211410646496465865013171795129260182783292121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082F00AtanArgument : Rat := ((2076318086996805670323 : Rat) / 58362585050000000000)
theorem q11EdgeS001G006082F00U_exact : q11EdgeS001G006082X + frequencyEdge 0 = q11EdgeS001G006082F00U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 2 + (1 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (14534226608977639692261 : Int) * 5006365377294567445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G006082X + frequencyEdge 0) = N3.frac (14534226608977639692261) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082F00U = N3.frac (14534226608977639692261) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14534226608977639692261 : Int) * 5006365377294567445000 = (14534226608977639692261 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X + frequencyEdge 0) = q11EdgeS001G006082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082F00LogArgument_exact : q11EdgeS001G006082F00U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082F00LogArgument := by
  have hBridge1 : q11EdgeS001G006082F00U = N3.frac (14534226608977639692261) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14534226608977639692261 : Int) * (14534226608977639692261 : Int) * (25063694290973776644765473509653828025000000 : Int) = (211243743121113659321549295129260182783292121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082F00U * q11EdgeS001G006082F00U) = N3.frac (211243743121113659321549295129260182783292121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00U ^ 2) = (q11EdgeS001G006082F00U * q11EdgeS001G006082F00U) := pow_two q11EdgeS001G006082F00U
  have hBridge8 : (q11EdgeS001G006082F00U ^ 2) = N3.frac (211243743121113659321549295129260182783292121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211243743121113659321549295129260182783292121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (211410646496465865013171795129260182783292121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082F00U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (211410646496465865013171795129260182783292121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082F00LogArgument = N3.frac (211410646496465865013171795129260182783292121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211410646496465865013171795129260182783292121 : Int) * 25063694290973776644765473509653828025000000 = (211410646496465865013171795129260182783292121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082F00U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082F00AtanArgument_exact : q11EdgeS001G006082F00U / q11EdgeS001G006082Y = q11EdgeS001G006082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G006082F00U = N3.frac (14534226608977639692261) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58362585050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14534226608977639692261 : Int) * 1001273075458913489 * (58362585050000000000 : Int) = (2076318086996805670323 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082F00U / q11EdgeS001G006082Y) = N3.frac (2076318086996805670323) (58362585050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082F00AtanArgument = N3.frac (2076318086996805670323) (58362585050000000000) := rfl
  have hInt10 : (58362585050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58362585050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2076318086996805670323 : Int) * 58362585050000000000 = (2076318086996805670323 : Int) * 58362585050000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082F00U / q11EdgeS001G006082Y) = q11EdgeS001G006082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082F00LogK : Int := 3
def q11EdgeS001G006082F00LogDown : Rat := ((1159288717377 : Rat) / 1099511627776)
def q11EdgeS001G006082F00LogUp : Rat := ((579644358689 : Rat) / 549755813888)
def q11EdgeS001G006082F00LogY : Rat := ((59777089601 : Rat) / 2258800345153)
theorem q11EdgeS001G006082F00LogK_exact : logRed q11EdgeS001G006082F00LogArgument = q11EdgeS001G006082F00LogK := by
  have hBridge1 : q11EdgeS001G006082F00LogArgument = N3.frac (211410646496465865013171795129260182783292121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12525698689380990225303191887667741703165719 : Int) * 211410646496465865013171795129260182783292121 + (105653461417123255424222388760370776839589698 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082F00LogArgument.num = (211410646496465865013171795129260182783292121 : Int) ∧ q11EdgeS001G006082F00LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (-12525698689380990225303191887667741703165719) (105653461417123255424222388760370776839589698) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211410646496465865013171795129260182783292121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211410646496465865013171795129260182783292121 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211410646496465865013171795129260182783292121 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200509554327790213158123788077230624200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211410646496465865013171795129260182783292121 : Int) * 1 * (200509554327790213158123788077230624200000000 : Int) = (211410646496465865013171795129260182783292121 : Int) * 25063694290973776644765473509653828025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082F00LogArgument / pow2z (3 : Int)) = N3.frac (211410646496465865013171795129260182783292121) (200509554327790213158123788077230624200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200509554327790213158123788077230624200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200509554327790213158123788077230624199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211410646496465865013171795129260182783292121 : Int) * 3 ≤ (4 : Int) * 200509554327790213158123788077230624200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167806277821763257592979766921141948450123637 rfl
  have hBridge42 : (q11EdgeS001G006082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200509554327790213158123788077230624200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200509554327790213158123788077230624199999999 rfl
  have hInt45 : (2 : Int) * 200509554327790213158123788077230624200000000 ≤ (211410646496465865013171795129260182783292121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233212830833817168723267809233319299949876363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G006082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211410646496465865013171795129260182783292121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G006082F00LogDown_exact : rdn (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK) = q11EdgeS001G006082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogArgument = N3.frac (211410646496465865013171795129260182783292121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200509554327790213158123788077230624200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211410646496465865013171795129260182783292121 : Int) * 1 * (200509554327790213158123788077230624200000000 : Int) = (211410646496465865013171795129260182783292121 : Int) * 25063694290973776644765473509653828025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK) = N3.frac (211410646496465865013171795129260182783292121) (200509554327790213158123788077230624200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200509554327790213158123788077230624200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159288717377 : Int) * 200509554327790213158123788077230624200000000 ≤ (211410646496465865013171795129260182783292121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7879033037653375459596551637713493425552896 rfl
  have hInt18 : (211410646496465865013171795129260182783292121 : Int) * 1099511627776 < ((1159288717377 : Int)+1) * 200509554327790213158123788077230624200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192630521290136837698527236439517130774447103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK)) = N3.frac (1159288717377) 1099511627776 := root129_rdn_cert (1159288717377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F00LogDown = N3.frac (1159288717377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159288717377 : Int) * 1099511627776 = (1159288717377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK)) = q11EdgeS001G006082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F00LogUp_exact : rup (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK) = q11EdgeS001G006082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogArgument = N3.frac (211410646496465865013171795129260182783292121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200509554327790213158123788077230624200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211410646496465865013171795129260182783292121 : Int) * 1 * (200509554327790213158123788077230624200000000 : Int) = (211410646496465865013171795129260182783292121 : Int) * 25063694290973776644765473509653828025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK) = N3.frac (211410646496465865013171795129260182783292121) (200509554327790213158123788077230624200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200509554327790213158123788077230624200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159288717378 : Int)-1) * 200509554327790213158123788077230624200000000 < (211410646496465865013171795129260182783292121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7879033037653375459596551637713493425552895 rfl
  have hInt18 : (211410646496465865013171795129260182783292121 : Int) * 1099511627776 ≤ (1159288717378 : Int) * 200509554327790213158123788077230624200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192630521290136837698527236439517130774447104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK)) = N3.frac (1159288717378) 1099511627776 := root129_rup_cert (1159288717378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F00LogUp = N3.frac (579644358689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159288717378 : Int) * 549755813888 = (579644358689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082F00LogArgument / pow2z q11EdgeS001G006082F00LogK)) = q11EdgeS001G006082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F00LogY_exact : logCoordinate q11EdgeS001G006082F00LogDown = q11EdgeS001G006082F00LogY := by
  have hBridge1 : q11EdgeS001G006082F00LogDown = N3.frac (1159288717377) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159288717377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59777089601 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082F00LogDown - (1 : Rat)) = N3.frac (59777089601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159288717377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258800345153 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082F00LogDown + (1 : Rat)) = N3.frac (2258800345153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59777089601 : Int) * 1099511627776 * (2258800345153 : Int) = (59777089601 : Int) * 1099511627776 * (2258800345153 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082F00LogDown - (1 : Rat)) / (q11EdgeS001G006082F00LogDown + (1 : Rat))) = N3.frac (59777089601) (2258800345153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082F00LogDown = ((q11EdgeS001G006082F00LogDown - (1 : Rat)) / (q11EdgeS001G006082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082F00LogDown = N3.frac (59777089601) (2258800345153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt23 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59777089601 : Int) * 2258800345153 = (59777089601 : Int) * 2258800345153 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082F00LogDown = q11EdgeS001G006082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082F00LogH0 : Rat := ((11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212 : Rat) / 11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785)
def q11EdgeS001G006082F00LogH1 : Rat := ((783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027 : Rat) / 2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865)
def q11EdgeS001G006082F00LogH2 : Rat := ((92091092759232939273055205140764377380052423421914914946767087092587333752672 : Rat) / 460225111388566917922993164175326977790438008385420095488245487818286008158985)
def q11EdgeS001G006082F00LogH3 : Rat := ((2578595462547935354139920820087373110922055968264175 : Rat) / 18040335764582834845750381981303411095274175849207733)
def q11EdgeS001G006082F00LogH4 : Rat := ((56156128695866925077580308 : Rat) / 505115720927067881128747491)
def q11EdgeS001G006082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F00LogP1 : Rat := ((3573300441165982339201 : Rat) / 5102178999263311930593409)
def q11EdgeS001G006082F00LogP2 : Rat := ((12768476042837004012757839912208635821318401 : Rat) / 26032230540523571205989007188028010238490874241281)
def q11EdgeS001G006082F00LogP3 : Rat := ((45625601076886742851528372790902689580105709346690391061804937601 : Rat) / 132821099967840380352956180137179502969823379043411282969190616974974316929)
def q11EdgeS001G006082F00LogP4 : Rat := ((163033980456502517132613258250787425818533025304014910381829122381578627749185821196801 : Rat) / 677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961)
def q11EdgeS001G006082F00LogP5 : Rat := ((582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001 : Rat) / 3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049)
def q11EdgeS001G006082F00LogP6 : Rat := ((2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201 : Rat) / 17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041)
theorem q11EdgeS001G006082F00LogH6_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 6 0 = q11EdgeS001G006082F00LogH6 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082F00LogH5_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 5 1 = q11EdgeS001G006082F00LogH5 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3573300441165982339201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5102178999263311930593409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH6)) = q11EdgeS001G006082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 5 0 q11EdgeS001G006082F00LogH6 q11EdgeS001G006082F00LogH5 q11EdgeS001G006082F00LogH6_exact hBridge32
theorem q11EdgeS001G006082F00LogH4_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 4 2 = q11EdgeS001G006082F00LogH4 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH4 = N3.frac (56156128695866925077580308) (505115720927067881128747491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56123968991896431236527499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3573300441165982339201 : Int) * (1 : Int) * (56123968991896431236527499 : Int) = (3573300441165982339201 : Int) * 5102178999263311930593409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH5) = N3.frac (3573300441165982339201) (56123968991896431236527499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56123968991896431236527499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505115720927067881128747491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56123968991896431236527499 + (3573300441165982339201 : Int) * 9) * (505115720927067881128747491 : Int) = (56156128695866925077580308 : Int) * 9 * 56123968991896431236527499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH5)) = N3.frac (56156128695866925077580308) (505115720927067881128747491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505115720927067881128747491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505115720927067881128747491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56156128695866925077580308 : Int) * 505115720927067881128747491 = (56156128695866925077580308 : Int) * 505115720927067881128747491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH5)) = q11EdgeS001G006082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 4 1 q11EdgeS001G006082F00LogH5 q11EdgeS001G006082F00LogH4 q11EdgeS001G006082F00LogH5_exact hBridge32
theorem q11EdgeS001G006082F00LogH3_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 3 3 = q11EdgeS001G006082F00LogH3 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH3 = N3.frac (2578595462547935354139920820087373110922055968264175) (18040335764582834845750381981303411095274175849207733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F00LogH4 = N3.frac (56156128695866925077580308) (505115720927067881128747491) := rfl
  have hInt19 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505115720927067881128747491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2577190823511833549392911711614773013610596549886819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3573300441165982339201 : Int) * (56156128695866925077580308 : Int) * (2577190823511833549392911711614773013610596549886819 : Int) = (200662719443114963858444067514299615922774053908 : Int) * 5102178999263311930593409 * 505115720927067881128747491 := rfl
  have hBridge23 : ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH4) = N3.frac (200662719443114963858444067514299615922774053908) (2577190823511833549392911711614773013610596549886819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2577190823511833549392911711614773013610596549886819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18040335764582834845750381981303411095274175849207733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2577190823511833549392911711614773013610596549886819 + (200662719443114963858444067514299615922774053908 : Int) * 7) * (18040335764582834845750381981303411095274175849207733 : Int) = (2578595462547935354139920820087373110922055968264175 : Int) * 7 * 2577190823511833549392911711614773013610596549886819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH4)) = N3.frac (2578595462547935354139920820087373110922055968264175) (18040335764582834845750381981303411095274175849207733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18040335764582834845750381981303411095274175849207733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18040335764582834845750381981303411095274175849207733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2578595462547935354139920820087373110922055968264175 : Int) * 18040335764582834845750381981303411095274175849207733 = (2578595462547935354139920820087373110922055968264175 : Int) * 18040335764582834845750381981303411095274175849207733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH4)) = q11EdgeS001G006082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 3 2 q11EdgeS001G006082F00LogH4 q11EdgeS001G006082F00LogH3 q11EdgeS001G006082F00LogH4_exact hBridge32
theorem q11EdgeS001G006082F00LogH2_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 2 4 = q11EdgeS001G006082F00LogH2 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH2 = N3.frac (92091092759232939273055205140764377380052423421914914946767087092587333752672) (460225111388566917922993164175326977790438008385420095488245487818286008158985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F00LogH3 = N3.frac (2578595462547935354139920820087373110922055968264175) (18040335764582834845750381981303411095274175849207733) := rfl
  have hInt19 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18040335764582834845750381981303411095274175849207733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92045022277713383584598632835065395558087601677084019097649097563657201631797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3573300441165982339201 : Int) * (2578595462547935354139920820087373110922055968264175 : Int) * (92045022277713383584598632835065395558087601677084019097649097563657201631797 : Int) = (9214096303911137691314461139796364392964348966179169823597905786026424175 : Int) * 5102178999263311930593409 * 18040335764582834845750381981303411095274175849207733 := rfl
  have hBridge23 : ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH3) = N3.frac (9214096303911137691314461139796364392964348966179169823597905786026424175) (92045022277713383584598632835065395558087601677084019097649097563657201631797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92045022277713383584598632835065395558087601677084019097649097563657201631797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (460225111388566917922993164175326977790438008385420095488245487818286008158985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92045022277713383584598632835065395558087601677084019097649097563657201631797 + (9214096303911137691314461139796364392964348966179169823597905786026424175 : Int) * 5) * (460225111388566917922993164175326977790438008385420095488245487818286008158985 : Int) = (92091092759232939273055205140764377380052423421914914946767087092587333752672 : Int) * 5 * 92045022277713383584598632835065395558087601677084019097649097563657201631797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH3)) = N3.frac (92091092759232939273055205140764377380052423421914914946767087092587333752672) (460225111388566917922993164175326977790438008385420095488245487818286008158985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (460225111388566917922993164175326977790438008385420095488245487818286008158985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (460225111388566917922993164175326977790438008385420095488245487818286008158985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92091092759232939273055205140764377380052423421914914946767087092587333752672 : Int) * 460225111388566917922993164175326977790438008385420095488245487818286008158985 = (92091092759232939273055205140764377380052423421914914946767087092587333752672 : Int) * 460225111388566917922993164175326977790438008385420095488245487818286008158985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH3)) = q11EdgeS001G006082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 2 3 q11EdgeS001G006082F00LogH3 q11EdgeS001G006082F00LogH2 q11EdgeS001G006082F00LogH3_exact hBridge32
theorem q11EdgeS001G006082F00LogH1_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 1 5 = q11EdgeS001G006082F00LogH1 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH1 = N3.frac (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027) (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F00LogH2 = N3.frac (92091092759232939273055205140764377380052423421914914946767087092587333752672) (460225111388566917922993164175326977790438008385420095488245487818286008158985) := rfl
  have hInt19 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (460225111388566917922993164175326977790438008385420095488245487818286008158985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3573300441165982339201 : Int) * (92091092759232939273055205140764377380052423421914914946767087092587333752672 : Int) * (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) = (329069142384024463721888140697831300188504741055360727679338682381883087037581582252004200144095072 : Int) * 5102178999263311930593409 * 460225111388566917922993164175326977790438008385420095488245487818286008158985 := rfl
  have hBridge23 : ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH2) = N3.frac (329069142384024463721888140697831300188504741055360727679338682381883087037581582252004200144095072) (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 + (329069142384024463721888140697831300188504741055360727679338682381883087037581582252004200144095072 : Int) * 3) * (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) = (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027 : Int) * 3 * 2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH2)) = N3.frac (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027) (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027 : Int) * 2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 = (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027 : Int) * 2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH2)) = q11EdgeS001G006082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 1 4 q11EdgeS001G006082F00LogH2 q11EdgeS001G006082F00LogH1 q11EdgeS001G006082F00LogH2_exact hBridge32
theorem q11EdgeS001G006082F00LogH0_exact : hsum (q11EdgeS001G006082F00LogY ^ 2) 0 6 = q11EdgeS001G006082F00LogH0 := by
  have hBridge1 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt2 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge6 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge8 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F00LogH0 = N3.frac (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212) (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F00LogH1 = N3.frac (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027) (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865) := rfl
  have hInt19 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3573300441165982339201 : Int) * (783046035229172231103769448038146327191551799693942121757568657557297604473412436561290127202365805027 : Int) * (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) = (2798058743137674482097459946470550678930070484987887529223157688375695916040809815417953213092447779265774635126674944963427 : Int) * 5102178999263311930593409 * 2348150898260364619920142679692345487674089884858660283089667956624747164159124564937114369006665129865 := rfl
  have hBridge23 : ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH1) = N3.frac (2798058743137674482097459946470550678930070484987887529223157688375695916040809815417953213092447779265774635126674944963427) (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 + (2798058743137674482097459946470550678930070484987887529223157688375695916040809815417953213092447779265774635126674944963427 : Int) * 1) * (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) = (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212 : Int) * 1 * 11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH1)) = N3.frac (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212) (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212 : Int) * 11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 = (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212 : Int) * 11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F00LogY ^ 2) * q11EdgeS001G006082F00LogH1)) = q11EdgeS001G006082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 0 5 q11EdgeS001G006082F00LogH1 q11EdgeS001G006082F00LogH0 q11EdgeS001G006082F00LogH1_exact hBridge32
theorem q11EdgeS001G006082F00LogP0_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F00LogP0 := by
  have hBridge1 : q11EdgeS001G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082F00LogP1_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F00LogP1 := by
  have hBridge1 : q11EdgeS001G006082F00LogP1 = N3.frac (3573300441165982339201) (5102178999263311930593409) := rfl
  have hBridge2 : q11EdgeS001G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt4 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge8 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge10 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3573300441165982339201 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 1 * 5102178999263311930593409 := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogP0 * (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3573300441165982339201 : Int) * 5102178999263311930593409 = (3573300441165982339201 : Int) * 5102178999263311930593409 := rfl
  have hBridge19 : (q11EdgeS001G006082F00LogP0 * (q11EdgeS001G006082F00LogY ^ 2)) = q11EdgeS001G006082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 0 q11EdgeS001G006082F00LogP0 q11EdgeS001G006082F00LogP1 q11EdgeS001G006082F00LogP0_exact hBridge19
theorem q11EdgeS001G006082F00LogP2_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F00LogP2 := by
  have hBridge1 : q11EdgeS001G006082F00LogP2 = N3.frac (12768476042837004012757839912208635821318401) (26032230540523571205989007188028010238490874241281) := rfl
  have hBridge2 : q11EdgeS001G006082F00LogP1 = N3.frac (3573300441165982339201) (5102178999263311930593409) := rfl
  have hBridge3 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt4 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge8 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge10 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge9.trans hBridge8
  have hInt11 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26032230540523571205989007188028010238490874241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3573300441165982339201 : Int) * (3573300441165982339201 : Int) * (26032230540523571205989007188028010238490874241281 : Int) = (12768476042837004012757839912208635821318401 : Int) * 5102178999263311930593409 * 5102178999263311930593409 := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogP1 * (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (12768476042837004012757839912208635821318401) (26032230540523571205989007188028010238490874241281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26032230540523571205989007188028010238490874241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26032230540523571205989007188028010238490874241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12768476042837004012757839912208635821318401 : Int) * 26032230540523571205989007188028010238490874241281 = (12768476042837004012757839912208635821318401 : Int) * 26032230540523571205989007188028010238490874241281 := rfl
  have hBridge19 : (q11EdgeS001G006082F00LogP1 * (q11EdgeS001G006082F00LogY ^ 2)) = q11EdgeS001G006082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 1 q11EdgeS001G006082F00LogP1 q11EdgeS001G006082F00LogP2 q11EdgeS001G006082F00LogP1_exact hBridge19
theorem q11EdgeS001G006082F00LogP3_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F00LogP3 := by
  have hBridge1 : q11EdgeS001G006082F00LogP3 = N3.frac (45625601076886742851528372790902689580105709346690391061804937601) (132821099967840380352956180137179502969823379043411282969190616974974316929) := rfl
  have hBridge2 : q11EdgeS001G006082F00LogP2 = N3.frac (12768476042837004012757839912208635821318401) (26032230540523571205989007188028010238490874241281) := rfl
  have hBridge3 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt4 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge8 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge10 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge9.trans hBridge8
  have hInt11 : (26032230540523571205989007188028010238490874241281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132821099967840380352956180137179502969823379043411282969190616974974316929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12768476042837004012757839912208635821318401 : Int) * (3573300441165982339201 : Int) * (132821099967840380352956180137179502969823379043411282969190616974974316929 : Int) = (45625601076886742851528372790902689580105709346690391061804937601 : Int) * 26032230540523571205989007188028010238490874241281 * 5102178999263311930593409 := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogP2 * (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (45625601076886742851528372790902689580105709346690391061804937601) (132821099967840380352956180137179502969823379043411282969190616974974316929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132821099967840380352956180137179502969823379043411282969190616974974316929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132821099967840380352956180137179502969823379043411282969190616974974316929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45625601076886742851528372790902689580105709346690391061804937601 : Int) * 132821099967840380352956180137179502969823379043411282969190616974974316929 = (45625601076886742851528372790902689580105709346690391061804937601 : Int) * 132821099967840380352956180137179502969823379043411282969190616974974316929 := rfl
  have hBridge19 : (q11EdgeS001G006082F00LogP2 * (q11EdgeS001G006082F00LogY ^ 2)) = q11EdgeS001G006082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 2 q11EdgeS001G006082F00LogP2 q11EdgeS001G006082F00LogP3 q11EdgeS001G006082F00LogP2_exact hBridge19
theorem q11EdgeS001G006082F00LogP4_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F00LogP4 := by
  have hBridge1 : q11EdgeS001G006082F00LogP4 = N3.frac (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801) (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961) := rfl
  have hBridge2 : q11EdgeS001G006082F00LogP3 = N3.frac (45625601076886742851528372790902689580105709346690391061804937601) (132821099967840380352956180137179502969823379043411282969190616974974316929) := rfl
  have hBridge3 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt4 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge8 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge10 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge9.trans hBridge8
  have hInt11 : (132821099967840380352956180137179502969823379043411282969190616974974316929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45625601076886742851528372790902689580105709346690391061804937601 : Int) * (3573300441165982339201 : Int) * (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 : Int) = (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801 : Int) * 132821099967840380352956180137179502969823379043411282969190616974974316929 * 5102178999263311930593409 := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogP3 * (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801) (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801 : Int) * 677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 = (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801 : Int) * 677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 := rfl
  have hBridge19 : (q11EdgeS001G006082F00LogP3 * (q11EdgeS001G006082F00LogY ^ 2)) = q11EdgeS001G006082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 3 q11EdgeS001G006082F00LogP3 q11EdgeS001G006082F00LogP4 q11EdgeS001G006082F00LogP3_exact hBridge19
theorem q11EdgeS001G006082F00LogP5_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F00LogP5 := by
  have hBridge1 : q11EdgeS001G006082F00LogP5 = N3.frac (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001) (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049) := rfl
  have hBridge2 : q11EdgeS001G006082F00LogP4 = N3.frac (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801) (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961) := rfl
  have hBridge3 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt4 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge8 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge10 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge9.trans hBridge8
  have hInt11 : (677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163033980456502517132613258250787425818533025304014910381829122381578627749185821196801 : Int) * (3573300441165982339201 : Int) * (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 : Int) = (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001 : Int) * 677677026914968144277097454456665364408106748876958234657912830194732226308549657990509197404520961 * 5102178999263311930593409 := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogP4 * (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001) (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001 : Int) * 3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 = (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001 : Int) * 3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 := rfl
  have hBridge19 : (q11EdgeS001G006082F00LogP4 * (q11EdgeS001G006082F00LogY ^ 2)) = q11EdgeS001G006082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 4 q11EdgeS001G006082F00LogP4 q11EdgeS001G006082F00LogP5 q11EdgeS001G006082F00LogP4_exact hBridge19
theorem q11EdgeS001G006082F00LogP6_exact : (q11EdgeS001G006082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F00LogP6 := by
  have hBridge1 : q11EdgeS001G006082F00LogP6 = N3.frac (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201) (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041) := rfl
  have hBridge2 : q11EdgeS001G006082F00LogP5 = N3.frac (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001) (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049) := rfl
  have hBridge3 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hInt4 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge8 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge10 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge9.trans hBridge8
  have hInt11 : (3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582569394290266587232997416814801325005150855729458012016197200394896258630299857018393633214708159358096001 : Int) * (3573300441165982339201 : Int) * (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 : Int) = (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201 : Int) * 3457629495008748670760390523627862294912124101288310372792584214433710671660451972143335409941543197319323516288984108946049 * 5102178999263311930593409 := rfl
  have hBridge15 : (q11EdgeS001G006082F00LogP5 * (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201) (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201 : Int) * 17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 = (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201 : Int) * 17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 := rfl
  have hBridge19 : (q11EdgeS001G006082F00LogP5 * (q11EdgeS001G006082F00LogY ^ 2)) = q11EdgeS001G006082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00LogY ^ 2) 5 q11EdgeS001G006082F00LogP5 q11EdgeS001G006082F00LogP6 q11EdgeS001G006082F00LogP5_exact hBridge19
def q11EdgeS001G006082F00LogPositive : QI := ⟨((1172289444583 : Rat) / 549755813888), ((146536180573 : Rat) / 68719476736)⟩
theorem q11EdgeS001G006082F00LogPositive_exact : logPos q11EdgeS001G006082F00LogArgument q11EdgeS001G006082F00LogK = q11EdgeS001G006082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082F00LogArgument q11EdgeS001G006082F00LogK q11EdgeS001G006082F00LogDown q11EdgeS001G006082F00LogUp q11EdgeS001G006082F00LogY q11EdgeS001G006082F00LogH0 q11EdgeS001G006082F00LogP6 q11EdgeS001G006082F00LogPositive
    q11EdgeS001G006082F00LogDown_exact q11EdgeS001G006082F00LogUp_exact q11EdgeS001G006082F00LogY_exact q11EdgeS001G006082F00LogH0_exact q11EdgeS001G006082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00LogDown = N3.frac (1159288717377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082F00LogUp = N3.frac (579644358689) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082F00LogY = N3.frac (59777089601) (2258800345153) := rfl
  have hBridge7 : q11EdgeS001G006082F00LogH0 = N3.frac (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212) (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785) := rfl
  have hBridge8 : q11EdgeS001G006082F00LogP6 = N3.frac (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201) (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159288717377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159288717376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258800345153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258800345152 rfl
  have hInt15 : (0 : Int) * 2258800345153 ≤ (59777089601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59777089601 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G006082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59777089601 : Int) * (11983484258948451818666850624317013402549440081448983329255527460701183173219506893292075148660539626490721758576456612443023212 : Int) * (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) = (716337812279334690404679734138280899592915761581156614383262949642850632832255967201357522024706472385746947757585137131095530051046818412 : Int) * 2258800345153 * 11980686200205314144184753164370542851870510010963995441726304303012807477303466083476657195447447178711455983941329937498059785 := rfl
  have hBridge21 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0) = N3.frac (716337812279334690404679734138280899592915761581156614383262949642850632832255967201357522024706472385746947757585137131095530051046818412) (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (716337812279334690404679734138280899592915761581156614383262949642850632832255967201357522024706472385746947757585137131095530051046818412 : Int) * (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) = (1432675624558669380809359468276561799185831523162313228766525899285701265664511934402715044049412944771493895515170274262191060102093636824 : Int) * 1 * 27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) = N3.frac (1432675624558669380809359468276561799185831523162313228766525899285701265664511934402715044049412944771493895515170274262191060102093636824) (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39848501143949054640193854894579293216558022257568711287549275338131802954740731750002601982707685080635869764574627264321305012696563136118411355733358515774273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59777089601 : Int) * (2081695473627208708978442780591014423226001014574028883436323069352407752734952776995243169201677726044965187062434293863503635201 : Int) * (39848501143949054640193854894579293216558022257568711287549275338131802954740731750002601982707685080635869764574627264321305012696563136118411355733358515774273 : Int) = (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * 2258800345153 * 17641444596667047886830297331079191828661999742957992742327433303343021075786691331237262675833522546780618990439012244255760523768395199170135991041 := rfl
  have hBridge31 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) = N3.frac (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801) (39848501143949054640193854894579293216558022257568711287549275338131802954740731750002601982707685080635869764574627264321305012696563136118411355733358515774273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258800345153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59777089601 : Int) * (59777089601 : Int) * (5102178999263311930593409 : Int) = (3573300441165982339201 : Int) * 2258800345153 * 2258800345153 := rfl
  have hBridge36 : (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) = N3.frac (3573300441165982339201) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G006082F00LogY ^ 2) = (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogY) := pow_two q11EdgeS001G006082F00LogY
  have hBridge38 : (q11EdgeS001G006082F00LogY ^ 2) = N3.frac (3573300441165982339201) (5102178999263311930593409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5102178999263311930593409 - (3573300441165982339201 : Int) * 1) * (5102178999263311930593409 : Int) = (5098605698822145948254208 : Int) * 1 * 5102178999263311930593409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2)) = N3.frac (5098605698822145948254208) (5102178999263311930593409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39848501143949054640193854894579293216558022257568711287549275338131802954740731750002601982707685080635869764574627264321305012696563136118411355733358515774273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5102178999263311930593409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39820593329123656381315453437405209885659656540384662579208570443837324288286442348059115017361795614676210334240279928949947896673639998702915679890012557541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5098605698822145948254208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * 5102178999263311930593409 * (39820593329123656381315453437405209885659656540384662579208570443837324288286442348059115017361795614676210334240279928949947896673639998702915679890012557541376 : Int) = (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * 39848501143949054640193854894579293216558022257568711287549275338131802954740731750002601982707685080635869764574627264321305012696563136118411355733358515774273 * (5098605698822145948254208 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))) = N3.frac (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801) (39820593329123656381315453437405209885659656540384662579208570443837324288286442348059115017361795614676210334240279928949947896673639998702915679890012557541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39820593329123656381315453437405209885659656540384662579208570443837324288286442348059115017361795614676210334240279928949947896673639998702915679890012557541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * (19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 : Int) = (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * 1 * 39820593329123656381315453437405209885659656540384662579208570443837324288286442348059115017361795614676210334240279928949947896673639998702915679890012557541376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2)))) = N3.frac (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801) (19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G006082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G006082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G006082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G006082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579644358689 : Int) * 1099511627776 - (1159288717377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G006082F00LogUp - q11EdgeS001G006082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159288717377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159288717377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159288717377 : Int) = (1 : Int) * 1099511627776 * (1159288717377 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G006082F00LogUp - q11EdgeS001G006082F00LogDown) / q11EdgeS001G006082F00LogDown) = N3.frac (1) (1159288717377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1432675624558669380809359468276561799185831523162313228766525899285701265664511934402715044049412944771493895515170274262191060102093636824 : Int) * 19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 - (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * 27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105) * (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) = (173920192950914497602948945771271058935706041089201733095024304332395462255850349604877275237544963936038506336344662971239905199696750192385663252905628654602011 : Int) * 27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 * 19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) = N3.frac (173920192950914497602948945771271058935706041089201733095024304332395462255850349604877275237544963936038506336344662971239905199696750192385663252905628654602011) (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G006082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((173920192950914497602948945771271058935706041089201733095024304332395462255850349604877275237544963936038506336344662971239905199696750192385663252905628654602011 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520) * (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 : Int) = (668077407983942614741464950614676288108039086520882091558522850218580319089273158370855037323745535974947156103083360461044046119784281591204910633377787183386561695156080438827 : Int) * 3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogK : Rat) * L2.lo)) = N3.frac (668077407983942614741464950614676288108039086520882091558522850218580319089273158370855037323745535974947156103083360461044046119784281591204910633377787183386561695156080438827) (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1432675624558669380809359468276561799185831523162313228766525899285701265664511934402715044049412944771493895515170274262191060102093636824 : Int) * 19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 + (124437696849009787468131907272840652912663998121108631412735068894662215280324324954948422476151893069315815341956860765453821265199394644801 : Int) * 27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105) * (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) = (173920192950914497644013385731444288800189570489239148556203423712361310622052922340115806280051991171171485753474787684114124262542514244985424270421428887386341 : Int) * 27061978124193547648349313255480291135791084964427614718027294857804438627512608403080302383295354667546172850321843288122469359625828972105 * 19910296664561828190657726718702604942829828270192331289604285221918662144143221174029557508680897807338105167120139964474973948336819999351457839945006278770688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) = N3.frac (173920192950914497644013385731444288800189570489239148556203423712361310622052922340115806280051991171171485753474787684114124262542514244985424270421428887386341) (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159288717377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((173920192950914497644013385731444288800189570489239148556203423712361310622052922340115806280051991171171485753474787684114124262542514244985424270421428887386341 : Int) * 1159288717377 + (1 : Int) * 3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520) * (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) = (173920192953748303321934390556407409777045272266324866621223130923289231214500776889907642413693370143161901723140781191761403073896068192837127084460719310928101 : Int) * 3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 * 1159288717377 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogUp - q11EdgeS001G006082F00LogDown) / q11EdgeS001G006082F00LogDown)) = N3.frac (173920192953748303321934390556407409777045272266324866621223130923289231214500776889907642413693370143161901723140781191761403073896068192837127084460719310928101) (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G006082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((173920192953748303321934390556407409777045272266324866621223130923289231214500776889907642413693370143161901723140781191761403073896068192837127084460719310928101 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520) * (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 : Int) = (668077407984212867515593010157722710665461229112633278212890258168470357860616823347917272673162202071469299119287542383494479844371129591051042524245193700034383277070293438933 : Int) * 3285198949652701651458524908585929815566921664581734662784707061616579253783631493714876988932348138210787352574823094138370701475575299892990543590926035997163520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogUp - q11EdgeS001G006082F00LogDown) / q11EdgeS001G006082F00LogDown)) + ((q11EdgeS001G006082F00LogK : Rat) * L2.hi)) = N3.frac (668077407984212867515593010157722710665461229112633278212890258168470357860616823347917272673162202071469299119287542383494479844371129591051042524245193700034383277070293438933) (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344578889166 : Int) * 313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 ≤ (668077407983942614741464950614676288108039086520882091558522850218580319089273158370855037323745535974947156103083360461044046119784281591204910633377787183386561695156080438827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81407603885622930541262974977626506606558974080007871099032027023632682270917366654717219143569992993801522909826391312742145440669116362660021140838485652911897678667162058752 rfl
  have hInt114 : (668077407983942614741464950614676288108039086520882091558522850218580319089273158370855037323745535974947156103083360461044046119784281591204910633377787183386561695156080438827 : Int) * 1099511627776 < ((2344578889166 : Int)+1) * 313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231893382371234145289055944069340982213223441746955044587070559876752149518445683206702171433016552779779729433811370197951471567118139867979488402668712299088102321332837941247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogK : Rat) * L2.lo))) = N3.frac (2344578889166) 1099511627776 := root129_rdn_cert (2344578889166 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344578889168 : Int)-1) * 313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 < (668077407984212867515593010157722710665461229112633278212890258168470357860616823347917272673162202071469299119287542383494479844371129591051042524245193700034383277070293438933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65252685221288261962166863975403849228703226976161169958369009811071992116854408287624500417116847394750680898098012999740245824792132996827439300287638155831555415195682603007 rfl
  have hInt118 : (668077407984212867515593010157722710665461229112633278212890258168470357860616823347917272673162202071469299119287542383494479844371129591051042524245193700034383277070293438933 : Int) * 1099511627776 ≤ (2344578889168 : Int) * 313300986256857075830318919046967488819782415826962915686102586900384831789363049861419390576586545773581252343637761510693617007787256230639509543507197952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248048301035568813868152055071563639591079188850801745727733577089312839672508641573794890159469698378830571445539748510953371182995123233812070243219559796168444584804317396992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogUp - q11EdgeS001G006082F00LogDown) / q11EdgeS001G006082F00LogDown)) + ((q11EdgeS001G006082F00LogK : Rat) * L2.hi))) = N3.frac (2344578889168) 1099511627776 := root129_rup_cert (2344578889168 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G006082F00LogPositive.lo = N3.frac (1172289444583) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G006082F00LogPositive.hi = N3.frac (146536180573) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344578889166 : Int) * 549755813888 = (1172289444583 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogK : Rat) * L2.lo))) = q11EdgeS001G006082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344578889168 : Int) * 68719476736 = (146536180573 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F00LogY * q11EdgeS001G006082F00LogP6) / ((1 : Rat) - (q11EdgeS001G006082F00LogY ^ 2))))) + ((q11EdgeS001G006082F00LogUp - q11EdgeS001G006082F00LogDown) / q11EdgeS001G006082F00LogDown)) + ((q11EdgeS001G006082F00LogK : Rat) * L2.hi))) = q11EdgeS001G006082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G006082F00LogValue : QI := ⟨((1172289444583 : Rat) / 549755813888), ((146536180573 : Rat) / 68719476736)⟩
theorem q11EdgeS001G006082F00LogValue_exact : logI q11EdgeS001G006082F00LogArgument = q11EdgeS001G006082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082F00LogArgument q11EdgeS001G006082F00LogK q11EdgeS001G006082F00LogPositive q11EdgeS001G006082F00LogValue q11EdgeS001G006082F00LogK_exact q11EdgeS001G006082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00LogArgument = N3.frac (211410646496465865013171795129260182783292121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (211410646496465865013171795129260182783292121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211410646496465865013171795129260182783292120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F00LogPositive.lo = N3.frac (1172289444583) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G006082F00LogPositive.hi = N3.frac (146536180573) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G006082F00LogValue.lo = N3.frac (1172289444583) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G006082F00LogValue.hi = N3.frac (146536180573) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172289444583 : Int) * 549755813888 = (1172289444583 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G006082F00LogPositive.lo = q11EdgeS001G006082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (146536180573 : Int) * 68719476736 = (146536180573 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G006082F00LogPositive.hi = q11EdgeS001G006082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082F00AtanMagnitude : Rat := ((2076318086996805670323 : Rat) / 58362585050000000000)
def q11EdgeS001G006082F00AtanReduced : Rat := ((58362585050000000000 : Rat) / 2076318086996805670323)
def q11EdgeS001G006082F00AtanRatio : Rat := ((58362585050000000000 : Rat) / 2076318086996805670323)
def q11EdgeS001G006082F00AtanDown : Rat := ((30905833403 : Rat) / 1099511627776)
def q11EdgeS001G006082F00AtanUp : Rat := ((7726458351 : Rat) / 274877906944)
def q11EdgeS001G006082F00AtanIndex : Nat := 0
theorem q11EdgeS001G006082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082F00AtanArgument = q11EdgeS001G006082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082F00AtanArgument = N3.frac (2076318086996805670323) (58362585050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58362585050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58362585049999999999 rfl
  have hInt5 : (0 : Int) * 58362585050000000000 ≤ (2076318086996805670323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076318086996805670323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082F00AtanMagnitude = N3.frac (2076318086996805670323) (58362585050000000000) := rfl
  have hInt8 : (58362585050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58362585050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2076318086996805670323 : Int) * 58362585050000000000 = (2076318086996805670323 : Int) * 58362585050000000000 := rfl
  have hBridge11 : q11EdgeS001G006082F00AtanArgument = q11EdgeS001G006082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082F00AtanMagnitude = q11EdgeS001G006082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G006082F00AtanMagnitude = N3.frac (2076318086996805670323) (58362585050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58362585050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58362585049999999999 rfl
  have hInt5 : (1 : Int) * 58362585050000000000 < (2076318086996805670323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2017955501946805670322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (58362585050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 58362585050000000000 * (2076318086996805670323 : Int) = (58362585050000000000 : Int) * 1 * (2076318086996805670323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082F00AtanMagnitude) = N3.frac (58362585050000000000) (2076318086996805670323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082F00AtanReduced = N3.frac (58362585050000000000) (2076318086996805670323) := rfl
  have hInt14 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58362585050000000000 : Int) * 2076318086996805670323 = (58362585050000000000 : Int) * 2076318086996805670323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082F00AtanMagnitude) = q11EdgeS001G006082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082F00AtanIndex_exact : atIdx q11EdgeS001G006082F00AtanReduced = q11EdgeS001G006082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G006082F00AtanReduced = N3.frac (58362585050000000000) (2076318086996805670323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2076318086996805670323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076318086996805670322 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (58362585050000000000 : Int) * 8 < (1 : Int) * 2076318086996805670323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609417406596805670322 rfl
  have hBridge13 : q11EdgeS001G006082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082F00AtanIndex]
theorem q11EdgeS001G006082F00AtanRatio_exact : (q11EdgeS001G006082F00AtanReduced - (q11EdgeS001G006082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082F00AtanReduced * ((q11EdgeS001G006082F00AtanIndex : Rat) / 4)) = q11EdgeS001G006082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G006082F00AtanReduced = N3.frac (58362585050000000000) (2076318086996805670323) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((58362585050000000000 : Int) * 1 - (0 : Int) * 2076318086996805670323) * (2076318086996805670323 : Int) = (58362585050000000000 : Int) * 2076318086996805670323 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082F00AtanReduced - ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (58362585050000000000) (2076318086996805670323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58362585050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2076318086996805670323 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082F00AtanReduced * ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082F00AtanReduced * ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (58362585050000000000 : Int) * 1 * (2076318086996805670323 : Int) = (58362585050000000000 : Int) * 2076318086996805670323 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F00AtanReduced - ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F00AtanReduced * ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (58362585050000000000) (2076318086996805670323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082F00AtanRatio = N3.frac (58362585050000000000) (2076318086996805670323) := rfl
  have hInt35 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2076318086996805670323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (58362585050000000000 : Int) * 2076318086996805670323 = (58362585050000000000 : Int) * 2076318086996805670323 := rfl
  have hBridge38 : ((q11EdgeS001G006082F00AtanReduced - ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F00AtanReduced * ((q11EdgeS001G006082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082F00AtanDown_exact : rdn q11EdgeS001G006082F00AtanRatio = q11EdgeS001G006082F00AtanDown := by
  have hBridge1 : q11EdgeS001G006082F00AtanRatio = N3.frac (58362585050000000000) (2076318086996805670323) := rfl
  have hInt2 : 0 < (2076318086996805670323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30905833403 : Int) * 2076318086996805670323 ≤ (58362585050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181805708631620800831 rfl
  have hInt4 : (58362585050000000000 : Int) * 1099511627776 < ((30905833403 : Int)+1) * 2076318086996805670323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894512378365184869491 rfl
  have hBridge5 : (rdn q11EdgeS001G006082F00AtanRatio) = N3.frac (30905833403) 1099511627776 := root129_rdn_cert (30905833403 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30905833403 : Int) * 1099511627776 = (30905833403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082F00AtanRatio) = q11EdgeS001G006082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082F00AtanUp_exact : rup q11EdgeS001G006082F00AtanRatio = q11EdgeS001G006082F00AtanUp := by
  have hBridge1 : q11EdgeS001G006082F00AtanRatio = N3.frac (58362585050000000000) (2076318086996805670323) := rfl
  have hInt2 : 0 < (2076318086996805670323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30905833404 : Int)-1) * 2076318086996805670323 < (58362585050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181805708631620800830 rfl
  have hInt4 : (58362585050000000000 : Int) * 1099511627776 ≤ (30905833404 : Int) * 2076318086996805670323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894512378365184869492 rfl
  have hBridge5 : (rup q11EdgeS001G006082F00AtanRatio) = N3.frac (30905833404) 1099511627776 := root129_rup_cert (30905833404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F00AtanUp = N3.frac (7726458351) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30905833404 : Int) * 274877906944 = (7726458351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082F00AtanRatio) = q11EdgeS001G006082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082F00AtanH0 : Rat := ((8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G006082F00AtanH1 : Rat := ((2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G006082F00AtanH2 : Rat := ((1223734428521878268866903017664599971113738059294561885538741513214517621613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G006082F00AtanH3 : Rat := ((144599805338760707089884164117730104687421840612559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G006082F00AtanH4 : Rat := ((13289587480915915006724255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G006082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F00AtanP1 : Rat := ((955170538333990560409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G006082F00AtanP2 : Rat := ((912350757301245330657121754526317878247281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G006082F00AtanP3 : Rat := ((871450564000854471274369356222173585945664130302263211870497929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G006082F00AtanP4 : Rat := ((832383904348155860026229429609227205299809553190184343803293981864467706440583892961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G006082F00AtanP5 : Rat := ((795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G006082F00AtanP6 : Rat := ((759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G006082F00AtanH6_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 6 0 = q11EdgeS001G006082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082F00AtanH5_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 5 1 = q11EdgeS001G006082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-955170538333990560409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH6)) = q11EdgeS001G006082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F00AtanDown ^ 2) 5 0 q11EdgeS001G006082F00AtanH6 q11EdgeS001G006082F00AtanH5 q11EdgeS001G006082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ee165344fdb83b4 : q11EdgeS001G006082F00AtanH4 = N3.frac (13289587480915915006724255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanH4_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 4 2 = q11EdgeS001G006082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH4 = N3.frac (13289587480915915006724255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ee165344fdb83b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955170538333990560409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-955170538333990560409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH5) = N3.frac (-955170538333990560409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-955170538333990560409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289587480915915006724255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH5)) = N3.frac (13289587480915915006724255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289587480915915006724255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289587480915915006724255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH5)) = q11EdgeS001G006082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F00AtanDown ^ 2) 4 1 q11EdgeS001G006082F00AtanH5 q11EdgeS001G006082F00AtanH4 q11EdgeS001G006082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_271c0f8ebbc5f95b : q11EdgeS001G006082F00AtanH3 = N3.frac (144599805338760707089884164117730104687421840612559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanH3_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 3 3 = q11EdgeS001G006082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH3 = N3.frac (144599805338760707089884164117730104687421840612559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_271c0f8ebbc5f95b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F00AtanH4 = N3.frac (13289587480915915006724255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ee165344fdb83b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-955170538333990560409 : Int) * (13289587480915915006724255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12693822428383116040090617311702036930783020295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH4) = N3.frac (-12693822428383116040090617311702036930783020295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12693822428383116040090617311702036930783020295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144599805338760707089884164117730104687421840612559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH4)) = N3.frac (144599805338760707089884164117730104687421840612559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144599805338760707089884164117730104687421840612559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144599805338760707089884164117730104687421840612559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH4)) = q11EdgeS001G006082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F00AtanDown ^ 2) 3 2 q11EdgeS001G006082F00AtanH4 q11EdgeS001G006082F00AtanH3 q11EdgeS001G006082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_349443874b65c766 : q11EdgeS001G006082F00AtanH2 = N3.frac (1223734428521878268866903017664599971113738059294561885538741513214517621613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanH2_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 2 4 = q11EdgeS001G006082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH2 = N3.frac (1223734428521878268866903017664599971113738059294561885538741513214517621613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_349443874b65c766
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F00AtanH3 = N3.frac (144599805338760707089884164117730104687421840612559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_271c0f8ebbc5f95b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-955170538333990560409 : Int) * (144599805338760707089884164117730104687421840612559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-138117473908414306864430070048512070941656248048410487906316856253576631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH3) = N3.frac (-138117473908414306864430070048512070941656248048410487906316856253576631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-138117473908414306864430070048512070941656248048410487906316856253576631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223734428521878268866903017664599971113738059294561885538741513214517621613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH3)) = N3.frac (1223734428521878268866903017664599971113738059294561885538741513214517621613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223734428521878268866903017664599971113738059294561885538741513214517621613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223734428521878268866903017664599971113738059294561885538741513214517621613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH3)) = q11EdgeS001G006082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F00AtanDown ^ 2) 2 3 q11EdgeS001G006082F00AtanH3 q11EdgeS001G006082F00AtanH2 q11EdgeS001G006082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_afdd1b61e1051a5c : q11EdgeS001G006082F00AtanH1 = N3.frac (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanH1_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 1 5 = q11EdgeS001G006082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH1 = N3.frac (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afdd1b61e1051a5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F00AtanH2 = N3.frac (1223734428521878268866903017664599971113738059294561885538741513214517621613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_349443874b65c766
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-955170538333990560409 : Int) * (1223734428521878268866903017664599971113738059294561885538741513214517621613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1168875072869080758417917882312655174265546612040545162986956946377260896925679057271131680519717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH2) = N3.frac (-1168875072869080758417917882312655174265546612040545162986956946377260896925679057271131680519717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1168875072869080758417917882312655174265546612040545162986956946377260896925679057271131680519717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH2)) = N3.frac (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH2)) = q11EdgeS001G006082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F00AtanDown ^ 2) 1 4 q11EdgeS001G006082F00AtanH2 q11EdgeS001G006082F00AtanH1 q11EdgeS001G006082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42130af4367cc1b8 : q11EdgeS001G006082F00AtanH0 = N3.frac (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanH0_exact : hsum (-q11EdgeS001G006082F00AtanDown ^ 2) 0 6 = q11EdgeS001G006082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge8 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (-955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F00AtanH0 = N3.frac (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42130af4367cc1b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F00AtanH1 = N3.frac (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afdd1b61e1051a5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-955170538333990560409 : Int) * (2465896151415782064407832152743520037191858176709893404125846100088286522379714156219250078731225563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2355351354423528053672933059208309003361944327932717187832922088985174536809354530868319594987144984879222291473756535267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH1) = N3.frac (-2355351354423528053672933059208309003361944327932717187832922088985174536809354530868319594987144984879222291473756535267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2355351354423528053672933059208309003361944327932717187832922088985174536809354530868319594987144984879222291473756535267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH1)) = N3.frac (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F00AtanDown ^ 2)) * q11EdgeS001G006082F00AtanH1)) = q11EdgeS001G006082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F00AtanDown ^ 2) 0 5 q11EdgeS001G006082F00AtanH1 q11EdgeS001G006082F00AtanH0 q11EdgeS001G006082F00AtanH1_exact hBridge33
theorem q11EdgeS001G006082F00AtanP0_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc622c258c4d5b72 : q11EdgeS001G006082F00AtanP1 = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanP1_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP1 = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc622c258c4d5b72
  have hBridge2 : q11EdgeS001G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge10 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (955170538333990560409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00AtanP0 * (q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (955170538333990560409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (955170538333990560409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F00AtanP0 * (q11EdgeS001G006082F00AtanDown ^ 2)) = q11EdgeS001G006082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00AtanDown ^ 2) 0 q11EdgeS001G006082F00AtanP0 q11EdgeS001G006082F00AtanP1 q11EdgeS001G006082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc085addcc2dc360 : q11EdgeS001G006082F00AtanP2 = N3.frac (912350757301245330657121754526317878247281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanP2_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP2 = N3.frac (912350757301245330657121754526317878247281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc085addcc2dc360
  have hBridge2 : q11EdgeS001G006082F00AtanP1 = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc622c258c4d5b72
  have hBridge3 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge10 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (955170538333990560409 : Int) * (955170538333990560409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (912350757301245330657121754526317878247281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00AtanP1 * (q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (912350757301245330657121754526317878247281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (912350757301245330657121754526317878247281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (912350757301245330657121754526317878247281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F00AtanP1 * (q11EdgeS001G006082F00AtanDown ^ 2)) = q11EdgeS001G006082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00AtanDown ^ 2) 1 q11EdgeS001G006082F00AtanP1 q11EdgeS001G006082F00AtanP2 q11EdgeS001G006082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d5dce592d5d1543 : q11EdgeS001G006082F00AtanP3 = N3.frac (871450564000854471274369356222173585945664130302263211870497929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanP3_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP3 = N3.frac (871450564000854471274369356222173585945664130302263211870497929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d5dce592d5d1543
  have hBridge2 : q11EdgeS001G006082F00AtanP2 = N3.frac (912350757301245330657121754526317878247281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc085addcc2dc360
  have hBridge3 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge10 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (912350757301245330657121754526317878247281 : Int) * (955170538333990560409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (871450564000854471274369356222173585945664130302263211870497929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00AtanP2 * (q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (871450564000854471274369356222173585945664130302263211870497929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871450564000854471274369356222173585945664130302263211870497929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (871450564000854471274369356222173585945664130302263211870497929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F00AtanP2 * (q11EdgeS001G006082F00AtanDown ^ 2)) = q11EdgeS001G006082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00AtanDown ^ 2) 2 q11EdgeS001G006082F00AtanP2 q11EdgeS001G006082F00AtanP3 q11EdgeS001G006082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_db847360d9698e4f : q11EdgeS001G006082F00AtanP4 = N3.frac (832383904348155860026229429609227205299809553190184343803293981864467706440583892961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanP4_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP4 = N3.frac (832383904348155860026229429609227205299809553190184343803293981864467706440583892961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db847360d9698e4f
  have hBridge2 : q11EdgeS001G006082F00AtanP3 = N3.frac (871450564000854471274369356222173585945664130302263211870497929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d5dce592d5d1543
  have hBridge3 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge10 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871450564000854471274369356222173585945664130302263211870497929 : Int) * (955170538333990560409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (832383904348155860026229429609227205299809553190184343803293981864467706440583892961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00AtanP3 * (q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (832383904348155860026229429609227205299809553190184343803293981864467706440583892961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832383904348155860026229429609227205299809553190184343803293981864467706440583892961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (832383904348155860026229429609227205299809553190184343803293981864467706440583892961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F00AtanP3 * (q11EdgeS001G006082F00AtanDown ^ 2)) = q11EdgeS001G006082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00AtanDown ^ 2) 3 q11EdgeS001G006082F00AtanP3 q11EdgeS001G006082F00AtanP4 q11EdgeS001G006082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f73b0b7366eff29 : q11EdgeS001G006082F00AtanP5 = N3.frac (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanP5_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP5 = N3.frac (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f73b0b7366eff29
  have hBridge2 : q11EdgeS001G006082F00AtanP4 = N3.frac (832383904348155860026229429609227205299809553190184343803293981864467706440583892961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db847360d9698e4f
  have hBridge3 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge10 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (832383904348155860026229429609227205299809553190184343803293981864467706440583892961 : Int) * (955170538333990560409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00AtanP4 * (q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F00AtanP4 * (q11EdgeS001G006082F00AtanDown ^ 2)) = q11EdgeS001G006082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00AtanDown ^ 2) 4 q11EdgeS001G006082F00AtanP4 q11EdgeS001G006082F00AtanP5 q11EdgeS001G006082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd04691ccfad565f : q11EdgeS001G006082F00AtanP6 = N3.frac (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanP6_exact : (q11EdgeS001G006082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G006082F00AtanP6 = N3.frac (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd04691ccfad565f
  have hBridge2 : q11EdgeS001G006082F00AtanP5 = N3.frac (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f73b0b7366eff29
  have hBridge3 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30905833403 : Int) * (30905833403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955170538333990560409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F00AtanDown ^ 2) = (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanDown) := pow_two q11EdgeS001G006082F00AtanDown
  have hBridge10 : (q11EdgeS001G006082F00AtanDown ^ 2) = N3.frac (955170538333990560409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795068582016776938817778285927116408084849754393700283520730841574525945707569234032266296089223260381049 : Int) * (955170538333990560409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F00AtanP5 * (q11EdgeS001G006082F00AtanDown ^ 2)) = N3.frac (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F00AtanP5 * (q11EdgeS001G006082F00AtanDown ^ 2)) = q11EdgeS001G006082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F00AtanDown ^ 2) 5 q11EdgeS001G006082F00AtanP5 q11EdgeS001G006082F00AtanP6 q11EdgeS001G006082F00AtanP5_exact hBridge19
def q11EdgeS001G006082F00AtanSeries : QI := ⟨((4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Rat) / (45045 * 2 ^ 520)), ((4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082F00AtanShifted : QI := ⟨((4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Rat) / (45045 * 2 ^ 520)), ((4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082F00AtanPositive : QI := ⟨((4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G006082F00AtanValue : QI := ⟨((1696211128469 : Rat) / 1099511627776), ((1696211128471 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e9e527025e7ad54f : q11EdgeS001G006082F00AtanSeries.lo = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c921e96555ae84a : q11EdgeS001G006082F00AtanSeries.hi = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanSeries_exact : atser q11EdgeS001G006082F00AtanRatio = q11EdgeS001G006082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082F00AtanRatio q11EdgeS001G006082F00AtanDown q11EdgeS001G006082F00AtanUp q11EdgeS001G006082F00AtanH0 q11EdgeS001G006082F00AtanP6 q11EdgeS001G006082F00AtanSeries
    q11EdgeS001G006082F00AtanDown_exact q11EdgeS001G006082F00AtanUp_exact q11EdgeS001G006082F00AtanH0_exact q11EdgeS001G006082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00AtanDown = N3.frac (30905833403) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082F00AtanUp = N3.frac (7726458351) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G006082F00AtanH0 = N3.frac (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42130af4367cc1b8
  have hBridge7 : q11EdgeS001G006082F00AtanP6 = N3.frac (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd04691ccfad565f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30905833403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30905833403 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30905833403 : Int) * (8945140476216714735104086997931227835549068627825326754770401748324358835751545384860852829520690440940525268594096308012573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (276457021324385869327102188622480933136715796043383358866972671949092568584528301964303035885667619109242484582480968524773955167375919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanH0) = N3.frac (276457021324385869327102188622480933136715796043383358866972671949092568584528301964303035885667619109242484582480968524773955167375919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30905833403 : Int) * (759426085497407354947942678569418883948142536819036671513766979812203796003183812488229463902414172639443060134546682393289041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) = N3.frac (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) / (13 : Rat)) = N3.frac (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((276457021324385869327102188622480933136715796043383358866972671949092568584528301964303035885667619109242484582480968524773955167375919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanH0) - ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) / (13 : Rat))) = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((276457021324385869327102188622480933136715796043383358866972671949092568584528301964303035885667619109242484582480968524773955167375919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23470696080275306100448004161460038397823484134226940928752118099038434745558596166347610709804014669100708003222810530973344426371636523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4344808404206428633967502684884039612031825105469346864525852164014180716429896593409136660555803191831438547910937752400310068777885468335652081724968639236867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanH0) + ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) / (13 : Rat))) = N3.frac (4344808404206428633967502684884039612031825105469346864525852164014180716429896593409136660555803191831438547910937752400310068777885468335652081724968639236867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7726458351 : Int) * 1099511627776 - (30905833403 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G006082F00AtanUp - q11EdgeS001G006082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4344808404206428633967502684884039612031825105469346864525852164014180716429896593409136660555803191831438547910937752400310068777885468335652081724968639236867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanH0) + ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F00AtanUp - q11EdgeS001G006082F00AtanDown)) = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082F00AtanSeries.lo = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9e527025e7ad54f
  have hBridge52 : q11EdgeS001G006082F00AtanSeries.hi = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c921e96555ae84a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanH0) - ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) / (13 : Rat))) = q11EdgeS001G006082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanH0) + ((q11EdgeS001G006082F00AtanDown * q11EdgeS001G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F00AtanUp - q11EdgeS001G006082F00AtanDown)) = q11EdgeS001G006082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9773093e3ec5ab1 : q11EdgeS001G006082F00AtanShifted.lo = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_208c339e564e13d6 : q11EdgeS001G006082F00AtanShifted.hi = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanShifted_exact : atanS q11EdgeS001G006082F00AtanReduced = q11EdgeS001G006082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082F00AtanReduced q11EdgeS001G006082F00AtanRatio q11EdgeS001G006082F00AtanIndex q11EdgeS001G006082F00AtanSeries q11EdgeS001G006082F00AtanShifted
    q11EdgeS001G006082F00AtanIndex_exact q11EdgeS001G006082F00AtanRatio_exact q11EdgeS001G006082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00AtanSeries.lo = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9e527025e7ad54f
  have hBridge5 : q11EdgeS001G006082F00AtanSeries.hi = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c921e96555ae84a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082F00AtanSeries.lo) = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082F00AtanSeries.hi) = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082F00AtanShifted.lo = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9773093e3ec5ab1
  have hBridge17 : q11EdgeS001G006082F00AtanShifted.hi = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208c339e564e13d6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082F00AtanSeries.lo) = q11EdgeS001G006082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082F00AtanSeries.hi) = q11EdgeS001G006082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ad55629b7e6a9f7d : q11EdgeS001G006082F00AtanPositive.lo = N3.frac (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a47f54ac10bdc63 : q11EdgeS001G006082F00AtanPositive.hi = N3.frac (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F00AtanPositive_exact : atanP q11EdgeS001G006082F00AtanMagnitude = q11EdgeS001G006082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082F00AtanMagnitude q11EdgeS001G006082F00AtanReduced q11EdgeS001G006082F00AtanShifted q11EdgeS001G006082F00AtanPositive
    q11EdgeS001G006082F00AtanReduced_exact q11EdgeS001G006082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00AtanMagnitude = N3.frac (2076318086996805670323) (58362585050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58362585050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58362585049999999999 rfl
  have hInt7 : (1 : Int) * 58362585050000000000 < (2076318086996805670323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2017955501946805670322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082F00AtanShifted.lo = N3.frac (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9773093e3ec5ab1
  have hBridge24 : q11EdgeS001G006082F00AtanShifted.hi = N3.frac (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208c339e564e13d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4344808404347047797416486554946623659247858281711792467862195789504631441676221463384273002914122380243933543751832156512673830106210922400125622536590480214787 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F00AtanShifted.hi) = N3.frac (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4344808404206428633804850761047731740755720436630428798428935418963988015793644414982800307769082120398649605691995930743442162315551391356006804850213198132477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F00AtanShifted.lo) = N3.frac (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082F00AtanPositive.lo = N3.frac (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad55629b7e6a9f7d
  have hBridge46 : q11EdgeS001G006082F00AtanPositive.hi = N3.frac (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a47f54ac10bdc63
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F00AtanShifted.hi) = q11EdgeS001G006082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F00AtanShifted.lo) = q11EdgeS001G006082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082F00AtanValue_exact : atanI q11EdgeS001G006082F00AtanArgument = q11EdgeS001G006082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082F00AtanArgument q11EdgeS001G006082F00AtanMagnitude q11EdgeS001G006082F00AtanPositive q11EdgeS001G006082F00AtanValue
    q11EdgeS001G006082F00AtanMagnitude_exact q11EdgeS001G006082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00AtanArgument = N3.frac (2076318086996805670323) (58362585050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58362585050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58362585049999999999 rfl
  have hInt7 : (0 : Int) * 58362585050000000000 ≤ (2076318086996805670323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076318086996805670323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F00AtanPositive.lo = N3.frac (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad55629b7e6a9f7d
  have hBridge10 : q11EdgeS001G006082F00AtanPositive.hi = N3.frac (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a47f54ac10bdc63
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696211128469 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2248233782499167843950424973241077880661179677027773798790828675182771437258199730436604887187724928780935448285002657071725844630765102032564919105674164160112748749737951232 rfl
  have hInt13 : (4549403951993463373012864474570832383432092879129467883220199520496864902667761912106951578125752418794269616150348966726881623615128126036374413023488825921768215788470218057 : Int) * 1099511627776 < ((1696211128469 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 700763816154466366744457624630906195570793142252423270054668518335035499922771576057733138988682126396298365445516210900477981791423048569178751399594674239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G006082F00AtanPositive.lo) = N3.frac (1696211128469) 1099511627776 := root129_rdn_cert (1696211128469 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696211128471 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2248233802122511667737894706961389031607130905163425791458632679471829503633698985338155260643581902748299332823896088363650084356928926474615405694522222265878453218101428223 rfl
  have hInt17 : (4549403951996145470722228370376197949781514135172290092828525758237916221910201393168868018648621696786803026901573947593153833710671656866182156430928923208634470456914530999 : Int) * 1099511627776 ≤ (1696211128471 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 700763796531122542956987890910595044624841914116771277386864514045977433547272321156182765532825152428934480906622779608553742065259224127128264810746616134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G006082F00AtanPositive.hi) = N3.frac (1696211128471) 1099511627776 := root129_rup_cert (1696211128471 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082F00AtanValue.lo = N3.frac (1696211128469) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082F00AtanValue.hi = N3.frac (1696211128471) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696211128469 : Int) * 1099511627776 = (1696211128469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082F00AtanPositive.lo) = q11EdgeS001G006082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696211128471 : Int) * 1099511627776 = (1696211128471 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082F00AtanPositive.hi) = q11EdgeS001G006082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082F00 : EV := ⟨⟨((87425507997 : Rat) / 274877906944), ((43712753999 : Rat) / 137438953472)⟩, ⟨((1172289444583 : Rat) / 1099511627776), ((146536180573 : Rat) / 137438953472)⟩, ⟨((1696211128469 : Rat) / 1099511627776), ((1696211128471 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082F00AtU_exact : edge q11EdgeS001G006082F00U q11EdgeS001G006082Y = q11EdgeS001G006082F00 := by
  refine q11Edge082_exact q11EdgeS001G006082F00U q11EdgeS001G006082Y q11EdgeS001G006082F00LogArgument q11EdgeS001G006082F00AtanArgument q11EdgeS001G006082F00LogValue q11EdgeS001G006082F00AtanValue q11EdgeS001G006082F00
    q11EdgeS001G006082F00LogArgument_exact q11EdgeS001G006082F00AtanArgument_exact q11EdgeS001G006082F00LogValue_exact q11EdgeS001G006082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F00U = N3.frac (14534226608977639692261) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (14534226608977639692261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534226608977639692261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082F00LogValue.lo = N3.frac (1172289444583) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G006082F00LogValue.hi = N3.frac (146536180573) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172289444583 : Int) * (1099511627776 : Int) = (1172289444583 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) = N3.frac (1172289444583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (146536180573 : Int) * (137438953472 : Int) = (146536180573 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) = N3.frac (146536180573) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082F00AtanValue.lo = N3.frac (1696211128469) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082F00AtanValue.hi = N3.frac (1696211128471) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172289444583 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72777816807 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) - (1 : Rat)) = N3.frac (72777816807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14534226608977639692261 : Int) * (72777816807 : Int) * (5504556945230558242493767352320000 : Int) = (1057769281579599483082622913630627 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) - (1 : Rat))) = N3.frac (1057769281579599483082622913630627) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1696211128469 : Int) * (8600870226922747253896511488 : Int) = (1082760724587811596123671875 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.lo) = N3.frac (1082760724587811596123671875) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1057769281579599483082622913630627 : Int) * 8600870226922747253896511488 + (1082760724587811596123671875 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (1750736145315798904601772913630627 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.lo)) = N3.frac (1750736145315798904601772913630627) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((146536180573 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9097227101 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) - (1 : Rat)) = N3.frac (9097227101) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14534226608977639692261 : Int) * (9097227101 : Int) * (688069618153819780311720919040000 : Int) = (132221160199266713711450069165361 : Int) * 5006365377294567445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) - (1 : Rat))) = N3.frac (132221160199266713711450069165361) (688069618153819780311720919040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1696211128471 : Int) * (8600870226922747253896511488 : Int) = (1082760724589088277671640625 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.hi) = N3.frac (1082760724589088277671640625) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((132221160199266713711450069165361 : Int) * 8600870226922747253896511488 + (1082760724589088277671640625 : Int) * 688069618153819780311720919040000) * (688069618153819780311720919040000 : Int) = (218842018166393775925181319165361 : Int) * 688069618153819780311720919040000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.hi)) = N3.frac (218842018166393775925181319165361) (688069618153819780311720919040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (349702031988 : Int) * 5504556945230558242493767352320000 ≤ (1750736145315798904601772913630627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1669488616920581789878244765335552 rfl
  have hInt80 : (1750736145315798904601772913630627 : Int) * 1099511627776 < ((349702031988 : Int)+1) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3835068328309976452615522586984447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.lo))) = N3.frac (349702031988) 1099511627776 := root129_rdn_cert (349702031988 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688069618153819780311720919040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((349702031992 : Int)-1) * 688069618153819780311720919040000 < (218842018166393775925181319165361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254344213873091841063057816027135 rfl
  have hInt84 : (218842018166393775925181319165361 : Int) * 1099511627776 ≤ (349702031992 : Int) * 688069618153819780311720919040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433725404280727939248663103012864 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.hi))) = N3.frac (349702031992) 1099511627776 := root129_rup_cert (349702031992 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082F00.g.lo = N3.frac (87425507997) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (349702031988 : Int) * 274877906944 = (87425507997 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.lo))) = q11EdgeS001G006082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082F00.g.hi = N3.frac (43712753999) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (349702031992 : Int) * 137438953472 = (43712753999 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F00AtanValue.hi))) = q11EdgeS001G006082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082F00.l.lo = N3.frac (1172289444583) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172289444583 : Int) * 1099511627776 = (1172289444583 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.lo) = q11EdgeS001G006082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082F00.l.hi = N3.frac (146536180573) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (146536180573 : Int) * 137438953472 = (146536180573 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F00LogValue.hi) = q11EdgeS001G006082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082F00.a.lo = N3.frac (1696211128469) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696211128469 : Int) * 1099511627776 = (1696211128469 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082F00AtanValue.lo = q11EdgeS001G006082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082F00.a.hi = N3.frac (1696211128471) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696211128471 : Int) * 1099511627776 = (1696211128471 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082F00AtanValue.hi = q11EdgeS001G006082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082F00_exact : edge (q11EdgeS001G006082X + frequencyEdge 0) q11EdgeS001G006082Y = q11EdgeS001G006082F00 := by
  rw [q11EdgeS001G006082F00U_exact]
  exact q11EdgeS001G006082F00AtU_exact

end Li2Lean.P0.Q11Data
end
