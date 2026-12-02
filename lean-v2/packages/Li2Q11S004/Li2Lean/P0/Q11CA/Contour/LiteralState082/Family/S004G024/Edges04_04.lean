/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082P04U : Rat := ((7482643261733223631699 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082P04LogArgument : Rat := ((79273146533976823325217053554959870797626601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082P04AtanArgument : Rat := ((7482643261733223631699 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082P04U_exact : q11EdgeS004G024082X - pinnedEdge 4 = q11EdgeS004G024082P04U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (24 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (7482643261733223631699 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 4) = N3.frac (7482643261733223631699) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P04U = N3.frac (7482643261733223631699) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7482643261733223631699 : Int) * 5887976825446319005000 = (7482643261733223631699 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 4) = q11EdgeS004G024082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P04LogArgument_exact : q11EdgeS004G024082P04U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P04LogArgument := by
  have hBridge1 : q11EdgeS004G024082P04U = N3.frac (7482643261733223631699) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7482643261733223631699 : Int) * (7482643261733223631699 : Int) * (34668271096992912541193318904224190025000000 : Int) = (55989950182361615854614553554959870797626601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082P04U * q11EdgeS004G024082P04U) = N3.frac (55989950182361615854614553554959870797626601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04U ^ 2) = (q11EdgeS004G024082P04U * q11EdgeS004G024082P04U) := pow_two q11EdgeS004G024082P04U
  have hBridge8 : (q11EdgeS004G024082P04U ^ 2) = N3.frac (55989950182361615854614553554959870797626601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((55989950182361615854614553554959870797626601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (79273146533976823325217053554959870797626601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P04U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (79273146533976823325217053554959870797626601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P04LogArgument = N3.frac (79273146533976823325217053554959870797626601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79273146533976823325217053554959870797626601 : Int) * 34668271096992912541193318904224190025000000 = (79273146533976823325217053554959870797626601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082P04U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P04AtanArgument_exact : q11EdgeS004G024082P04U / q11EdgeS004G024082Y = q11EdgeS004G024082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P04U = N3.frac (7482643261733223631699) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7482643261733223631699 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (7482643261733223631699 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P04U / q11EdgeS004G024082Y) = N3.frac (7482643261733223631699) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P04AtanArgument = N3.frac (7482643261733223631699) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7482643261733223631699 : Int) * 4825266453950000000000 = (7482643261733223631699 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P04U / q11EdgeS004G024082Y) = q11EdgeS004G024082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P04LogK : Int := 1
def q11EdgeS004G024082P04LogDown : Rat := ((1257082393013 : Rat) / 1099511627776)
def q11EdgeS004G024082P04LogUp : Rat := ((628541196507 : Rat) / 549755813888)
def q11EdgeS004G024082P04LogY : Rat := ((157570765237 : Rat) / 2356594020789)
theorem q11EdgeS004G024082P04LogK_exact : logRed q11EdgeS004G024082P04LogArgument = q11EdgeS004G024082P04LogK := by
  have hBridge1 : q11EdgeS004G024082P04LogArgument = N3.frac (79273146533976823325217053554959870797626601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11550617500295000859775721742230233058933401 : Int) * 79273146533976823325217053554959870797626601 + (-26411867817031853167767760646080130992107253 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P04LogArgument.num = (79273146533976823325217053554959870797626601 : Int) ∧ q11EdgeS004G024082P04LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (11550617500295000859775721742230233058933401) (-26411867817031853167767760646080130992107253) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 79273146533976823325217053554959870797626601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79273146533976823325217053554959870797626601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79273146533976823325217053554959870797626601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69336542193985825082386637808448380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79273146533976823325217053554959870797626601 : Int) * 1 * (69336542193985825082386637808448380050000000 : Int) = (79273146533976823325217053554959870797626601 : Int) * 34668271096992912541193318904224190025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P04LogArgument / pow2z (1 : Int)) = N3.frac (79273146533976823325217053554959870797626601) (69336542193985825082386637808448380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (69336542193985825082386637808448380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69336542193985825082386637808448380049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79273146533976823325217053554959870797626601 : Int) * 3 ≤ (4 : Int) * 69336542193985825082386637808448380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39526729174012830353895390568913907807120197 rfl
  have hBridge42 : (q11EdgeS004G024082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (69336542193985825082386637808448380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69336542193985825082386637808448380049999999 rfl
  have hInt45 : (2 : Int) * 69336542193985825082386637808448380050000000 ≤ (79273146533976823325217053554959870797626601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99146355213958819810877885047982852292879803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79273146533976823325217053554959870797626601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G024082P04LogDown_exact : rdn (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK) = q11EdgeS004G024082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogArgument = N3.frac (79273146533976823325217053554959870797626601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69336542193985825082386637808448380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79273146533976823325217053554959870797626601 : Int) * 1 * (69336542193985825082386637808448380050000000 : Int) = (79273146533976823325217053554959870797626601 : Int) * 34668271096992912541193318904224190025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK) = N3.frac (79273146533976823325217053554959870797626601) (69336542193985825082386637808448380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (69336542193985825082386637808448380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1257082393013 : Int) * 69336542193985825082386637808448380050000000 ≤ (79273146533976823325217053554959870797626601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35683253799135049188903517319782952298069376 rfl
  have hInt18 : (79273146533976823325217053554959870797626601 : Int) * 1099511627776 < ((1257082393013 : Int)+1) * 69336542193985825082386637808448380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33653288394850775893483120488665427751930623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK)) = N3.frac (1257082393013) 1099511627776 := root129_rdn_cert (1257082393013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P04LogDown = N3.frac (1257082393013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257082393013 : Int) * 1099511627776 = (1257082393013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK)) = q11EdgeS004G024082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P04LogUp_exact : rup (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK) = q11EdgeS004G024082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogArgument = N3.frac (79273146533976823325217053554959870797626601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69336542193985825082386637808448380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79273146533976823325217053554959870797626601 : Int) * 1 * (69336542193985825082386637808448380050000000 : Int) = (79273146533976823325217053554959870797626601 : Int) * 34668271096992912541193318904224190025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK) = N3.frac (79273146533976823325217053554959870797626601) (69336542193985825082386637808448380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (69336542193985825082386637808448380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1257082393014 : Int)-1) * 69336542193985825082386637808448380050000000 < (79273146533976823325217053554959870797626601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35683253799135049188903517319782952298069375 rfl
  have hInt18 : (79273146533976823325217053554959870797626601 : Int) * 1099511627776 ≤ (1257082393014 : Int) * 69336542193985825082386637808448380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33653288394850775893483120488665427751930624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK)) = N3.frac (1257082393014) 1099511627776 := root129_rup_cert (1257082393014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P04LogUp = N3.frac (628541196507) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257082393014 : Int) * 549755813888 = (628541196507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P04LogArgument / pow2z q11EdgeS004G024082P04LogK)) = q11EdgeS004G024082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P04LogY_exact : logCoordinate q11EdgeS004G024082P04LogDown = q11EdgeS004G024082P04LogY := by
  have hBridge1 : q11EdgeS004G024082P04LogDown = N3.frac (1257082393013) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1257082393013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (157570765237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P04LogDown - (1 : Rat)) = N3.frac (157570765237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1257082393013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2356594020789 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P04LogDown + (1 : Rat)) = N3.frac (2356594020789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157570765237 : Int) * 1099511627776 * (2356594020789 : Int) = (157570765237 : Int) * 1099511627776 * (2356594020789 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P04LogDown - (1 : Rat)) / (q11EdgeS004G024082P04LogDown + (1 : Rat))) = N3.frac (157570765237) (2356594020789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P04LogDown = ((q11EdgeS004G024082P04LogDown - (1 : Rat)) / (q11EdgeS004G024082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P04LogDown = N3.frac (157570765237) (2356594020789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt23 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157570765237 : Int) * 2356594020789 = (157570765237 : Int) * 2356594020789 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P04LogDown = q11EdgeS004G024082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P04LogH0 : Rat := ((226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548 : Rat) / 225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265)
def q11EdgeS004G024082P04LogH1 : Rat := ((13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907 : Rat) / 40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465)
def q11EdgeS004G024082P04LogH2 : Rat := ((1470098168913549640507066704185707364389601774585211674284173363759502016608 : Rat) / 7327011087511379274340448549380841311771775714648277759880753399649877733665)
def q11EdgeS004G024082P04LogH3 : Rat := ((37827035062161014448407255992216706792315501077775 : Rat) / 263868350076855969220919369316644007090007327498773)
def q11EdgeS004G024082P04LogH4 : Rat := ((756942544216289966851892 : Rat) / 6787654351889235934000859)
def q11EdgeS004G024082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P04LogP1 : Rat := ((24828546057373767666169 : Rat) / 5553535378818465764182521)
def q11EdgeS004G024082P04LogP2 : Rat := ((616456699323130462677328536759539421027136561 : Rat) / 30841755203788360038808757452594754075455401915441)
def q11EdgeS004G024082P04LogP3 : Rat := ((15305723551520956999804022539688656295571651126961756294221822704809 : Rat) / 171280778669097177841724771284227459236223328394375324256952676874932206761)
def q11EdgeS004G024082P04LogP4 : Rat := ((380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721 : Rat) / 951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481)
def q11EdgeS004G024082P04LogP5 : Rat := ((9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849 : Rat) / 5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601)
def q11EdgeS004G024082P04LogP6 : Rat := ((234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481 : Rat) / 29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121)
theorem q11EdgeS004G024082P04LogH6_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 6 0 = q11EdgeS004G024082P04LogH6 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P04LogH5_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 5 1 = q11EdgeS004G024082P04LogH5 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24828546057373767666169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5553535378818465764182521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH6)) = q11EdgeS004G024082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 5 0 q11EdgeS004G024082P04LogH6 q11EdgeS004G024082P04LogH5 q11EdgeS004G024082P04LogH6_exact hBridge32
theorem q11EdgeS004G024082P04LogH4_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 4 2 = q11EdgeS004G024082P04LogH4 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH4 = N3.frac (756942544216289966851892) (6787654351889235934000859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61088889167003123406007731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24828546057373767666169 : Int) * (1 : Int) * (61088889167003123406007731 : Int) = (24828546057373767666169 : Int) * 5553535378818465764182521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH5) = N3.frac (24828546057373767666169) (61088889167003123406007731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61088889167003123406007731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6787654351889235934000859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61088889167003123406007731 + (24828546057373767666169 : Int) * 9) * (6787654351889235934000859 : Int) = (756942544216289966851892 : Int) * 9 * 61088889167003123406007731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH5)) = N3.frac (756942544216289966851892) (6787654351889235934000859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6787654351889235934000859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6787654351889235934000859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (756942544216289966851892 : Int) * 6787654351889235934000859 = (756942544216289966851892 : Int) * 6787654351889235934000859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH5)) = q11EdgeS004G024082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 4 1 q11EdgeS004G024082P04LogH5 q11EdgeS004G024082P04LogH4 q11EdgeS004G024082P04LogH5_exact hBridge32
theorem q11EdgeS004G024082P04LogH3_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 3 3 = q11EdgeS004G024082P04LogH3 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH3 = N3.frac (37827035062161014448407255992216706792315501077775) (263868350076855969220919369316644007090007327498773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P04LogH4 = N3.frac (756942544216289966851892) (6787654351889235934000859) := rfl
  have hInt19 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6787654351889235934000859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37695478582407995602988481330949143870001046785539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24828546057373767666169 : Int) * (756942544216289966851892 : Int) * (37695478582407995602988481330949143870001046785539 : Int) = (18793782821859835059824951609651846044922041748 : Int) * 5553535378818465764182521 * 6787654351889235934000859 := rfl
  have hBridge23 : ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH4) = N3.frac (18793782821859835059824951609651846044922041748) (37695478582407995602988481330949143870001046785539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37695478582407995602988481330949143870001046785539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (263868350076855969220919369316644007090007327498773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37695478582407995602988481330949143870001046785539 + (18793782821859835059824951609651846044922041748 : Int) * 7) * (263868350076855969220919369316644007090007327498773 : Int) = (37827035062161014448407255992216706792315501077775 : Int) * 7 * 37695478582407995602988481330949143870001046785539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH4)) = N3.frac (37827035062161014448407255992216706792315501077775) (263868350076855969220919369316644007090007327498773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (263868350076855969220919369316644007090007327498773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263868350076855969220919369316644007090007327498773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37827035062161014448407255992216706792315501077775 : Int) * 263868350076855969220919369316644007090007327498773 = (37827035062161014448407255992216706792315501077775 : Int) * 263868350076855969220919369316644007090007327498773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH4)) = q11EdgeS004G024082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 3 2 q11EdgeS004G024082P04LogH4 q11EdgeS004G024082P04LogH3 q11EdgeS004G024082P04LogH4_exact hBridge32
theorem q11EdgeS004G024082P04LogH2_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 2 4 = q11EdgeS004G024082P04LogH2 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH2 = N3.frac (1470098168913549640507066704185707364389601774585211674284173363759502016608) (7327011087511379274340448549380841311771775714648277759880753399649877733665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P04LogH3 = N3.frac (37827035062161014448407255992216706792315501077775) (263868350076855969220919369316644007090007327498773) := rfl
  have hInt19 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (263868350076855969220919369316644007090007327498773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465402217502275854868089709876168262354355142929655551976150679929975546733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24828546057373767666169 : Int) * (37827035062161014448407255992216706792315501077775 : Int) * (1465402217502275854868089709876168262354355142929655551976150679929975546733 : Int) = (939190282254757127795398861907820407049326331111224461604536765905293975 : Int) * 5553535378818465764182521 * 263868350076855969220919369316644007090007327498773 := rfl
  have hBridge23 : ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH3) = N3.frac (939190282254757127795398861907820407049326331111224461604536765905293975) (1465402217502275854868089709876168262354355142929655551976150679929975546733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1465402217502275854868089709876168262354355142929655551976150679929975546733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7327011087511379274340448549380841311771775714648277759880753399649877733665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1465402217502275854868089709876168262354355142929655551976150679929975546733 + (939190282254757127795398861907820407049326331111224461604536765905293975 : Int) * 5) * (7327011087511379274340448549380841311771775714648277759880753399649877733665 : Int) = (1470098168913549640507066704185707364389601774585211674284173363759502016608 : Int) * 5 * 1465402217502275854868089709876168262354355142929655551976150679929975546733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH3)) = N3.frac (1470098168913549640507066704185707364389601774585211674284173363759502016608) (7327011087511379274340448549380841311771775714648277759880753399649877733665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7327011087511379274340448549380841311771775714648277759880753399649877733665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7327011087511379274340448549380841311771775714648277759880753399649877733665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1470098168913549640507066704185707364389601774585211674284173363759502016608 : Int) * 7327011087511379274340448549380841311771775714648277759880753399649877733665 = (1470098168913549640507066704185707364389601774585211674284173363759502016608 : Int) * 7327011087511379274340448549380841311771775714648277759880753399649877733665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH3)) = q11EdgeS004G024082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 2 3 q11EdgeS004G024082P04LogH3 q11EdgeS004G024082P04LogH2 q11EdgeS004G024082P04LogH3_exact hBridge32
theorem q11EdgeS004G024082P04LogH1_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 1 5 = q11EdgeS004G024082P04LogH1 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH1 = N3.frac (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907) (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P04LogH2 = N3.frac (1470098168913549640507066704185707364389601774585211674284173363759502016608) (7327011087511379274340448549380841311771775714648277759880753399649877733665) := rfl
  have hInt19 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7327011087511379274340448549380841311771775714648277759880753399649877733665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24828546057373767666169 : Int) * (1470098168913549640507066704185707364389601774585211674284173363759502016608 : Int) * (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) = (36500400095730908062319636294299885245646807897332157640596696253793458962601890267201221237734752 : Int) * 5553535378818465764182521 * 7327011087511379274340448549380841311771775714648277759880753399649877733665 := rfl
  have hBridge23 : ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH2) = N3.frac (36500400095730908062319636294299885245646807897332157640596696253793458962601890267201221237734752) (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 + (36500400095730908062319636294299885245646807897332157640596696253793458962601890267201221237734752 : Int) * 3) * (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) = (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907 : Int) * 3 * 40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH2)) = N3.frac (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907) (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907 : Int) * 40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 = (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907 : Int) * 40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH2)) = q11EdgeS004G024082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 1 4 q11EdgeS004G024082P04LogH2 q11EdgeS004G024082P04LogH1 q11EdgeS004G024082P04LogH2_exact hBridge32
theorem q11EdgeS004G024082P04LogH0_exact : hsum (q11EdgeS004G024082P04LogY ^ 2) 0 6 = q11EdgeS004G024082P04LogH0 := by
  have hBridge1 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt2 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge6 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge8 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P04LogH0 = N3.frac (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548) (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P04LogH1 = N3.frac (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907) (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465) := rfl
  have hInt19 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24828546057373767666169 : Int) * (13600105498592266410242137610476222383556333245918676326727429359416358956440691424739937247533157907 : Int) * (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) = (337670845756940314922571985714909308446352175495301451494293807930493695978298026999188878762556558581381204782341938748283 : Int) * 5553535378818465764182521 * 40690815295489606506539453922545767494932059314064032507260497989487696492434268603418208078886269465 := rfl
  have hBridge23 : ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH1) = N3.frac (337670845756940314922571985714909308446352175495301451494293807930493695978298026999188878762556558581381204782341938748283) (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 + (337670845756940314922571985714909308446352175495301451494293807930493695978298026999188878762556558581381204782341938748283 : Int) * 1) * (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) = (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548 : Int) * 1 * 225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH1)) = N3.frac (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548) (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548 : Int) * 225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 = (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548 : Int) * 225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P04LogY ^ 2) * q11EdgeS004G024082P04LogH1)) = q11EdgeS004G024082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 0 5 q11EdgeS004G024082P04LogH1 q11EdgeS004G024082P04LogH0 q11EdgeS004G024082P04LogH1_exact hBridge32
theorem q11EdgeS004G024082P04LogP0_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P04LogP0 := by
  have hBridge1 : q11EdgeS004G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P04LogP1_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P04LogP1 := by
  have hBridge1 : q11EdgeS004G024082P04LogP1 = N3.frac (24828546057373767666169) (5553535378818465764182521) := rfl
  have hBridge2 : q11EdgeS004G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt4 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge8 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge10 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24828546057373767666169 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 1 * 5553535378818465764182521 := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogP0 * (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24828546057373767666169 : Int) * 5553535378818465764182521 = (24828546057373767666169 : Int) * 5553535378818465764182521 := rfl
  have hBridge19 : (q11EdgeS004G024082P04LogP0 * (q11EdgeS004G024082P04LogY ^ 2)) = q11EdgeS004G024082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 0 q11EdgeS004G024082P04LogP0 q11EdgeS004G024082P04LogP1 q11EdgeS004G024082P04LogP0_exact hBridge19
theorem q11EdgeS004G024082P04LogP2_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P04LogP2 := by
  have hBridge1 : q11EdgeS004G024082P04LogP2 = N3.frac (616456699323130462677328536759539421027136561) (30841755203788360038808757452594754075455401915441) := rfl
  have hBridge2 : q11EdgeS004G024082P04LogP1 = N3.frac (24828546057373767666169) (5553535378818465764182521) := rfl
  have hBridge3 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt4 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge8 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge10 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge9.trans hBridge8
  have hInt11 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30841755203788360038808757452594754075455401915441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24828546057373767666169 : Int) * (24828546057373767666169 : Int) * (30841755203788360038808757452594754075455401915441 : Int) = (616456699323130462677328536759539421027136561 : Int) * 5553535378818465764182521 * 5553535378818465764182521 := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogP1 * (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (616456699323130462677328536759539421027136561) (30841755203788360038808757452594754075455401915441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30841755203788360038808757452594754075455401915441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30841755203788360038808757452594754075455401915441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616456699323130462677328536759539421027136561 : Int) * 30841755203788360038808757452594754075455401915441 = (616456699323130462677328536759539421027136561 : Int) * 30841755203788360038808757452594754075455401915441 := rfl
  have hBridge19 : (q11EdgeS004G024082P04LogP1 * (q11EdgeS004G024082P04LogY ^ 2)) = q11EdgeS004G024082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 1 q11EdgeS004G024082P04LogP1 q11EdgeS004G024082P04LogP2 q11EdgeS004G024082P04LogP1_exact hBridge19
theorem q11EdgeS004G024082P04LogP3_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P04LogP3 := by
  have hBridge1 : q11EdgeS004G024082P04LogP3 = N3.frac (15305723551520956999804022539688656295571651126961756294221822704809) (171280778669097177841724771284227459236223328394375324256952676874932206761) := rfl
  have hBridge2 : q11EdgeS004G024082P04LogP2 = N3.frac (616456699323130462677328536759539421027136561) (30841755203788360038808757452594754075455401915441) := rfl
  have hBridge3 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt4 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge8 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge10 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge9.trans hBridge8
  have hInt11 : (30841755203788360038808757452594754075455401915441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171280778669097177841724771284227459236223328394375324256952676874932206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616456699323130462677328536759539421027136561 : Int) * (24828546057373767666169 : Int) * (171280778669097177841724771284227459236223328394375324256952676874932206761 : Int) = (15305723551520956999804022539688656295571651126961756294221822704809 : Int) * 30841755203788360038808757452594754075455401915441 * 5553535378818465764182521 := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogP2 * (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (15305723551520956999804022539688656295571651126961756294221822704809) (171280778669097177841724771284227459236223328394375324256952676874932206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171280778669097177841724771284227459236223328394375324256952676874932206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171280778669097177841724771284227459236223328394375324256952676874932206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15305723551520956999804022539688656295571651126961756294221822704809 : Int) * 171280778669097177841724771284227459236223328394375324256952676874932206761 = (15305723551520956999804022539688656295571651126961756294221822704809 : Int) * 171280778669097177841724771284227459236223328394375324256952676874932206761 := rfl
  have hBridge19 : (q11EdgeS004G024082P04LogP2 * (q11EdgeS004G024082P04LogY ^ 2)) = q11EdgeS004G024082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 2 q11EdgeS004G024082P04LogP2 q11EdgeS004G024082P04LogP3 q11EdgeS004G024082P04LogP2_exact hBridge19
theorem q11EdgeS004G024082P04LogP4_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P04LogP4 := by
  have hBridge1 : q11EdgeS004G024082P04LogP4 = N3.frac (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721) (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481) := rfl
  have hBridge2 : q11EdgeS004G024082P04LogP3 = N3.frac (15305723551520956999804022539688656295571651126961756294221822704809) (171280778669097177841724771284227459236223328394375324256952676874932206761) := rfl
  have hBridge3 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt4 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge8 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge10 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge9.trans hBridge8
  have hInt11 : (171280778669097177841724771284227459236223328394375324256952676874932206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15305723551520956999804022539688656295571651126961756294221822704809 : Int) * (24828546057373767666169 : Int) * (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 : Int) = (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721 : Int) * 171280778669097177841724771284227459236223328394375324256952676874932206761 * 5553535378818465764182521 := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogP3 * (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721) (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721 : Int) * 951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 = (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721 : Int) * 951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 := rfl
  have hBridge19 : (q11EdgeS004G024082P04LogP3 * (q11EdgeS004G024082P04LogY ^ 2)) = q11EdgeS004G024082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 3 q11EdgeS004G024082P04LogP3 q11EdgeS004G024082P04LogP4 q11EdgeS004G024082P04LogP3_exact hBridge19
theorem q11EdgeS004G024082P04LogP5_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P04LogP5 := by
  have hBridge1 : q11EdgeS004G024082P04LogP5 = N3.frac (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849) (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601) := rfl
  have hBridge2 : q11EdgeS004G024082P04LogP4 = N3.frac (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721) (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481) := rfl
  have hBridge3 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt4 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge8 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge10 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge9.trans hBridge8
  have hInt11 : (951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380018862140368477841230599728636066970081446388785325720138542362647208660478754942906721 : Int) * (24828546057373767666169 : Int) * (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 : Int) = (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849 : Int) * 951213864050406385867156065721849110271139048900198162507388264689322775147814071248737331714224481 * 5553535378818465764182521 := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogP4 * (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849) (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849 : Int) * 5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 = (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849 : Int) * 5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 := rfl
  have hBridge19 : (q11EdgeS004G024082P04LogP4 * (q11EdgeS004G024082P04LogY ^ 2)) = q11EdgeS004G024082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 4 q11EdgeS004G024082P04LogP4 q11EdgeS004G024082P04LogP5 q11EdgeS004G024082P04LogP4_exact hBridge19
theorem q11EdgeS004G024082P04LogP6_exact : (q11EdgeS004G024082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P04LogP6 := by
  have hBridge1 : q11EdgeS004G024082P04LogP6 = N3.frac (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481) (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121) := rfl
  have hBridge2 : q11EdgeS004G024082P04LogP5 = N3.frac (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849) (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601) := rfl
  have hBridge3 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hInt4 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge8 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge10 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge9.trans hBridge8
  have hInt11 : (5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9435315821322911114234382356964584043141524140174099317292790675681002488891418229191705436744566214949234421849 : Int) * (24828546057373767666169 : Int) * (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 : Int) = (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481 : Int) * 5282599846826550221331394922033167057261720516226928176959506533506500971167116425309391148501569447402383774030980450496601 * 5553535378818465764182521 := rfl
  have hBridge15 : (q11EdgeS004G024082P04LogP5 * (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481) (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481 : Int) * 29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 = (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481 : Int) * 29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 := rfl
  have hBridge19 : (q11EdgeS004G024082P04LogP5 * (q11EdgeS004G024082P04LogY ^ 2)) = q11EdgeS004G024082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04LogY ^ 2) 5 q11EdgeS004G024082P04LogP5 q11EdgeS004G024082P04LogP6 q11EdgeS004G024082P04LogP5_exact hBridge19
def q11EdgeS004G024082P04LogPositive : QI := ⟨((227344520887 : Rat) / 274877906944), ((454689041775 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082P04LogPositive_exact : logPos q11EdgeS004G024082P04LogArgument q11EdgeS004G024082P04LogK = q11EdgeS004G024082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P04LogArgument q11EdgeS004G024082P04LogK q11EdgeS004G024082P04LogDown q11EdgeS004G024082P04LogUp q11EdgeS004G024082P04LogY q11EdgeS004G024082P04LogH0 q11EdgeS004G024082P04LogP6 q11EdgeS004G024082P04LogPositive
    q11EdgeS004G024082P04LogDown_exact q11EdgeS004G024082P04LogUp_exact q11EdgeS004G024082P04LogY_exact q11EdgeS004G024082P04LogH0_exact q11EdgeS004G024082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P04LogDown = N3.frac (1257082393013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P04LogUp = N3.frac (628541196507) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082P04LogY = N3.frac (157570765237) (2356594020789) := rfl
  have hBridge7 : q11EdgeS004G024082P04LogH0 = N3.frac (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548) (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265) := rfl
  have hBridge8 : q11EdgeS004G024082P04LogP6 = N3.frac (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481) (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1257082393013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257082393012 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2356594020789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2356594020788 rfl
  have hInt15 : (0 : Int) * 2356594020789 ≤ (157570765237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157570765237 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G024082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157570765237 : Int) * (226315553182226033116321132539355944535753285369647229021428739963486368573682722887456476897996360697461131538329838987769548 : Int) * (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) = (35660714899958326545241624688460817199623573881932150289643121227111230534573414864622331293349298547140021539558547726213845162165602876 : Int) * 2356594020789 * 225977882336469092801398560553641035227306933194151927569934446155555874877704424860457288019233804138879750333547497049021265 := rfl
  have hBridge21 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0) = N3.frac (35660714899958326545241624688460817199623573881932150289643121227111230534573414864622331293349298547140021539558547726213845162165602876) (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35660714899958326545241624688460817199623573881932150289643121227111230534573414864622331293349298547140021539558547726213845162165602876 : Int) * (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) = (71321429799916653090483249376921634399247147763864300579286242454222461069146829729244662586698597094280043079117095452427690324331205752 : Int) * 1 * 532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) = N3.frac (71321429799916653090483249376921634399247147763864300579286242454222461069146829729244662586698597094280043079117095452427690324331205752) (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (69135646563698877504910774525170107182352909209008298725455485408105048279283119754350665392915126487265938499183933416263756603221062047486396267650361590094469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157570765237 : Int) * (234265173435583297243188856536139806081806449124282814386742757360372062729470541260538866058167248900738154130921524948060780751726481 : Int) * (69135646563698877504910774525170107182352909209008298725455485408105048279283119754350665392915126487265938499183933416263756603221062047486396267650361590094469 : Int) = (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * 2356594020789 * 29337105141492254804360992770629742956882340733440430221736277665321040406164155026535774319319710634470118365397112408002051585154851299673254111121 := rfl
  have hBridge31 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) = N3.frac (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997) (69135646563698877504910774525170107182352909209008298725455485408105048279283119754350665392915126487265938499183933416263756603221062047486396267650361590094469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2356594020789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (157570765237 : Int) * (157570765237 : Int) * (5553535378818465764182521 : Int) = (24828546057373767666169 : Int) * 2356594020789 * 2356594020789 := rfl
  have hBridge36 : (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) = N3.frac (24828546057373767666169) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G024082P04LogY ^ 2) = (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogY) := pow_two q11EdgeS004G024082P04LogY
  have hBridge38 : (q11EdgeS004G024082P04LogY ^ 2) = N3.frac (24828546057373767666169) (5553535378818465764182521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5553535378818465764182521 - (24828546057373767666169 : Int) * 1) * (5553535378818465764182521 : Int) = (5528706832761091996516352 : Int) * 1 * 5553535378818465764182521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2)) = N3.frac (5528706832761091996516352) (5553535378818465764182521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (69135646563698877504910774525170107182352909209008298725455485408105048279283119754350665392915126487265938499183933416263756603221062047486396267650361590094469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5553535378818465764182521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68826557403763011307537351616146341849777495190609999684111790653995914799388493356427142602192989305084509047158097320297636780305246780658428704124713228566528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5528706832761091996516352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * 5553535378818465764182521 * (68826557403763011307537351616146341849777495190609999684111790653995914799388493356427142602192989305084509047158097320297636780305246780658428704124713228566528 : Int) = (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * 69135646563698877504910774525170107182352909209008298725455485408105048279283119754350665392915126487265938499183933416263756603221062047486396267650361590094469 * (5528706832761091996516352 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))) = N3.frac (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997) (68826557403763011307537351616146341849777495190609999684111790653995914799388493356427142602192989305084509047158097320297636780305246780658428704124713228566528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (68826557403763011307537351616146341849777495190609999684111790653995914799388493356427142602192989305084509047158097320297636780305246780658428704124713228566528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * (34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 : Int) = (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * 1 * 68826557403763011307537351616146341849777495190609999684111790653995914799388493356427142602192989305084509047158097320297636780305246780658428704124713228566528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2)))) = N3.frac (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997) (34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G024082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G024082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G024082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((628541196507 : Int) * 1099511627776 - (1257082393013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G024082P04LogUp - q11EdgeS004G024082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1257082393013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1257082393013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1257082393013 : Int) = (1 : Int) * 1099511627776 * (1257082393013 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G024082P04LogUp - q11EdgeS004G024082P04LogDown) / q11EdgeS004G024082P04LogDown) = N3.frac (1) (1257082393013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((71321429799916653090483249376921634399247147763864300579286242454222461069146829729244662586698597094280043079117095452427690324331205752 : Int) * 34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 - (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * 532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085) * (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) = (1774418743156889719040447338294286107938431724471173895689132934069246808353415325571954454269886919160169373018518511659364812937104004923259881931152191300771323 : Int) * 532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 * 34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) = N3.frac (1774418743156889719040447338294286107938431724471173895689132934069246808353415325571954454269886919160169373018518511659364812937104004923259881931152191300771323) (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G024082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1774418743156889719040447338294286107938431724471173895689132934069246808353415325571954454269886919160169373018518511659364812937104004923259881931152191300771323 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640) * (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 : Int) = (1045036657236052527012323056053260255376602408136411169766898664034047827861402895971851809123670349484353714899815807003324063210860121661461687368635345523323496109442246545163 : Int) * 13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogK : Rat) * L2.lo)) = N3.frac (1045036657236052527012323056053260255376602408136411169766898664034047827861402895971851809123670349484353714899815807003324063210860121661461687368635345523323496109442246545163) (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((71321429799916653090483249376921634399247147763864300579286242454222461069146829729244662586698597094280043079117095452427690324331205752 : Int) * 34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 + (36913342646623384472064900610510558390327028811834951581727089145141240103318840098271691715765659163020358000572157370060923902237221720087140997 : Int) * 532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085) * (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) = (1774418743156918142314285238300329597911901817601134447501318046981964738212057084326834009776762588362790512576074037335025253498278951834664604591876658399339013 : Int) * 532538126344683241174075009657621817120103636264223101772966518454873242529400064232201770626444828062710740600707159944860135123513078085 * 34413278701881505653768675808073170924888747595304999842055895326997957399694246678213571301096494652542254523579048660148818390152623390329214352062356614283264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) = N3.frac (1774418743156918142314285238300329597911901817601134447501318046981964738212057084326834009776762588362790512576074037335025253498278951834664604591876658399339013) (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1257082393013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1774418743156918142314285238300329597911901817601134447501318046981964738212057084326834009776762588362790512576074037335025253498278951834664604591876658399339013 : Int) * 1257082393013 + (1 : Int) * 13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640) * (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) = (1774418743167457715832985667048565064298217761923695697906166513174688264521433058346112471907654596603033643826505612893113849885057032599002097747220184171340293 : Int) * 13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 * 1257082393013 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogUp - q11EdgeS004G024082P04LogDown) / q11EdgeS004G024082P04LogDown)) = N3.frac (1774418743167457715832985667048565064298217761923695697906166513174688264521433058346112471907654596603033643826505612893113849885057032599002097747220184171340293) (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G024082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1774418743167457715832985667048565064298217761923695697906166513174688264521433058346112471907654596603033643826505612893113849885057032599002097747220184171340293 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640) * (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 : Int) = (1045036657237060369725277333192399748940873093107136226703459842902306674249953583044133859374357945082000093966179070293250382804244956085470963844186641078042058953293718188277 : Int) * 13249112300224379676700940186108170806082167824192424939191519700894213598882284971112224950922150441228767991577933734157295080208760005276747525544007296499056640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogUp - q11EdgeS004G024082P04LogDown) / q11EdgeS004G024082P04LogDown)) + ((q11EdgeS004G024082P04LogK : Rat) * L2.hi)) = N3.frac (1045036657237060369725277333192399748940873093107136226703459842902306674249953583044133859374357945082000093966179070293250382804244956085470963844186641078042058953293718188277) (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (909378083548 : Int) * 1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 ≤ (1045036657236052527012323056053260255376602408136411169766898664034047827861402895971851809123670349484353714899815807003324063210860121661461687368635345523323496109442246545163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831086769440686374764439589816669365682866424435223394492715482702622950706536472090187507418925107097074860759207449956549235434340871895725789241290267248047542334482429247488 rfl
  have hInt114 : (1045036657236052527012323056053260255376602408136411169766898664034047827861402895971851809123670349484353714899815807003324063210860121661461687368635345523323496109442246545163 : Int) * 1099511627776 < ((909378083548 : Int)+1) * 1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432447042149926005902382861403668578927936018515256583991583194827113911369487103798658408463390570662931852304789221162882744718624674261800944685864969615952457665517570752511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogK : Rat) * L2.lo))) = N3.frac (909378083548) 1099511627776 := root129_rdn_cert (909378083548 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((909378083550 : Int)-1) * 1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 < (1045036657237060369725277333192399748940873093107136226703459842902306674249953583044133859374357945082000093966179070293250382804244956085470963844186641078042058953293718188277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675687739712611173214306147375868327512470240753405161257194456760191000958549738321488690356391231026470896129363458064478994416054279495628297668414940390530841827861910781951 rfl
  have hInt118 : (1045036657237060369725277333192399748940873093107136226703459842902306674249953583044133859374357945082000093966179070293250382804244956085470963844186641078042058953293718188277 : Int) * 1099511627776 ≤ (909378083550 : Int) * 1263533811590612380666822451220337944610802442950479978484298677529736862076023575888845915882315677760006713063996671119431980152965546157526733927155236864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587846071878001207452516303844469617098332202197074817227104220769545861117473837567357225525924446733535816934633213054952985736911266661898436258740296473469158172138089218048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogUp - q11EdgeS004G024082P04LogDown) / q11EdgeS004G024082P04LogDown)) + ((q11EdgeS004G024082P04LogK : Rat) * L2.hi))) = N3.frac (909378083550) 1099511627776 := root129_rup_cert (909378083550 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G024082P04LogPositive.lo = N3.frac (227344520887) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G024082P04LogPositive.hi = N3.frac (454689041775) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (909378083548 : Int) * 274877906944 = (227344520887 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogK : Rat) * L2.lo))) = q11EdgeS004G024082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (909378083550 : Int) * 549755813888 = (454689041775 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P04LogY * q11EdgeS004G024082P04LogP6) / ((1 : Rat) - (q11EdgeS004G024082P04LogY ^ 2))))) + ((q11EdgeS004G024082P04LogUp - q11EdgeS004G024082P04LogDown) / q11EdgeS004G024082P04LogDown)) + ((q11EdgeS004G024082P04LogK : Rat) * L2.hi))) = q11EdgeS004G024082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G024082P04LogValue : QI := ⟨((227344520887 : Rat) / 274877906944), ((454689041775 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082P04LogValue_exact : logI q11EdgeS004G024082P04LogArgument = q11EdgeS004G024082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P04LogArgument q11EdgeS004G024082P04LogK q11EdgeS004G024082P04LogPositive q11EdgeS004G024082P04LogValue q11EdgeS004G024082P04LogK_exact q11EdgeS004G024082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P04LogArgument = N3.frac (79273146533976823325217053554959870797626601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (79273146533976823325217053554959870797626601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79273146533976823325217053554959870797626600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P04LogPositive.lo = N3.frac (227344520887) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G024082P04LogPositive.hi = N3.frac (454689041775) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G024082P04LogValue.lo = N3.frac (227344520887) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G024082P04LogValue.hi = N3.frac (454689041775) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227344520887 : Int) * 274877906944 = (227344520887 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G024082P04LogPositive.lo = q11EdgeS004G024082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (454689041775 : Int) * 549755813888 = (454689041775 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G024082P04LogPositive.hi = q11EdgeS004G024082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P04AtanMagnitude : Rat := ((7482643261733223631699 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082P04AtanReduced : Rat := ((4825266453950000000000 : Rat) / 7482643261733223631699)
def q11EdgeS004G024082P04AtanRatio : Rat := ((-3146863969399670895097 : Rat) / 44406372408782894526796)
def q11EdgeS004G024082P04AtanDown : Rat := ((-77917049687 : Rat) / 1099511627776)
def q11EdgeS004G024082P04AtanUp : Rat := ((-38958524843 : Rat) / 549755813888)
def q11EdgeS004G024082P04AtanIndex : Nat := 3
theorem q11EdgeS004G024082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P04AtanArgument = q11EdgeS004G024082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P04AtanArgument = N3.frac (7482643261733223631699) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (7482643261733223631699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7482643261733223631699 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P04AtanMagnitude = N3.frac (7482643261733223631699) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7482643261733223631699 : Int) * 4825266453950000000000 = (7482643261733223631699 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082P04AtanArgument = q11EdgeS004G024082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P04AtanMagnitude = q11EdgeS004G024082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P04AtanMagnitude = N3.frac (7482643261733223631699) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (7482643261733223631699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657376807783223631698 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (7482643261733223631699 : Int) = (4825266453950000000000 : Int) * 1 * (7482643261733223631699 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P04AtanMagnitude) = N3.frac (4825266453950000000000) (7482643261733223631699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P04AtanReduced = N3.frac (4825266453950000000000) (7482643261733223631699) := rfl
  have hInt14 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 7482643261733223631699 = (4825266453950000000000 : Int) * 7482643261733223631699 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P04AtanMagnitude) = q11EdgeS004G024082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P04AtanIndex_exact : atIdx q11EdgeS004G024082P04AtanReduced = q11EdgeS004G024082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P04AtanReduced = N3.frac (4825266453950000000000) (7482643261733223631699) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7482643261733223631699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7482643261733223631698 rfl
  have hInt12 : (1 : Int) * 7482643261733223631699 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31119488369866776368301 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7482643261733223631699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7482643261733223631698 rfl
  have hInt24 : (3 : Int) * 7482643261733223631699 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16154201846400329104903 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7482643261733223631699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7482643261733223631698 rfl
  have hInt36 : (5 : Int) * 7482643261733223631699 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1188915322933881841505 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G024082P04AtanIndex]
theorem q11EdgeS004G024082P04AtanRatio_exact : (q11EdgeS004G024082P04AtanReduced - (q11EdgeS004G024082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P04AtanReduced * ((q11EdgeS004G024082P04AtanIndex : Rat) / 4)) = q11EdgeS004G024082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P04AtanReduced = N3.frac (4825266453950000000000) (7482643261733223631699) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G024082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G024082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29930573046932894526796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 4 - (3 : Int) * 7482643261733223631699) * (29930573046932894526796 : Int) = (-3146863969399670895097 : Int) * 7482643261733223631699 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082P04AtanReduced - ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3146863969399670895097) (29930573046932894526796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (3 : Int) * (7482643261733223631699 : Int) = (3618949840462500000000 : Int) * 7482643261733223631699 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082P04AtanReduced * ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3618949840462500000000) (7482643261733223631699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7482643261733223631699 + (3618949840462500000000 : Int) * 1) * (7482643261733223631699 : Int) = (11101593102195723631699 : Int) * 1 * 7482643261733223631699 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P04AtanReduced * ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11101593102195723631699) (7482643261733223631699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29930573046932894526796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7482643261733223631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44406372408782894526796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11101593102195723631699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3146863969399670895097 : Int) * 7482643261733223631699 * (44406372408782894526796 : Int) = (-3146863969399670895097 : Int) * 29930573046932894526796 * (11101593102195723631699 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P04AtanReduced - ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P04AtanReduced * ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3146863969399670895097) (44406372408782894526796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P04AtanRatio = N3.frac (-3146863969399670895097) (44406372408782894526796) := rfl
  have hInt35 : (44406372408782894526796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44406372408782894526796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3146863969399670895097 : Int) * 44406372408782894526796 = (-3146863969399670895097 : Int) * 44406372408782894526796 := rfl
  have hBridge38 : ((q11EdgeS004G024082P04AtanReduced - ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P04AtanReduced * ((q11EdgeS004G024082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P04AtanDown_exact : rdn q11EdgeS004G024082P04AtanRatio = q11EdgeS004G024082P04AtanDown := by
  have hBridge1 : q11EdgeS004G024082P04AtanRatio = N3.frac (-3146863969399670895097) (44406372408782894526796) := rfl
  have hInt2 : 0 < (44406372408782894526796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77917049687 : Int) * 44406372408782894526796 ≤ (-3146863969399670895097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10285868653250877498580 rfl
  have hInt4 : (-3146863969399670895097 : Int) * 1099511627776 < ((-77917049687 : Int)+1) * 44406372408782894526796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34120503755532017028215 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P04AtanRatio) = N3.frac (-77917049687) 1099511627776 := root129_rdn_cert (-77917049687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77917049687 : Int) * 1099511627776 = (-77917049687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P04AtanRatio) = q11EdgeS004G024082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P04AtanUp_exact : rup q11EdgeS004G024082P04AtanRatio = q11EdgeS004G024082P04AtanUp := by
  have hBridge1 : q11EdgeS004G024082P04AtanRatio = N3.frac (-3146863969399670895097) (44406372408782894526796) := rfl
  have hInt2 : 0 < (44406372408782894526796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77917049686 : Int)-1) * 44406372408782894526796 < (-3146863969399670895097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10285868653250877498579 rfl
  have hInt4 : (-3146863969399670895097 : Int) * 1099511627776 ≤ (-77917049686 : Int) * 44406372408782894526796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34120503755532017028216 rfl
  have hBridge5 : (rup q11EdgeS004G024082P04AtanRatio) = N3.frac (-77917049686) 1099511627776 := root129_rup_cert (-77917049686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P04AtanUp = N3.frac (-38958524843) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77917049686 : Int) * 549755813888 = (-38958524843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P04AtanRatio) = q11EdgeS004G024082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P04AtanH0 : Rat := ((8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G024082P04AtanH1 : Rat := ((2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G024082P04AtanH2 : Rat := ((1220050027849179432915493474001665786946170533100262267698393091720838153013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G024082P04AtanH3 : Rat := ((144125845011609369709066723406274524016588081973279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G024082P04AtanH4 : Rat := ((13243544416073583080586215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P04AtanP1 : Rat := ((6071066631926426797969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082P04AtanP2 : Rat := ((36857850049290487800285815556873094342524961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082P04AtanP3 : Rat := ((223766463558795285711213542523101772233981842413510639929686604209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082P04AtanP4 : Rat := ((1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082P04AtanP5 : Rat := ((8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082P04AtanP6 : Rat := ((50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082P04AtanH6_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 6 0 = q11EdgeS004G024082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P04AtanH5_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 5 1 = q11EdgeS004G024082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6071066631926426797969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH6)) = q11EdgeS004G024082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P04AtanDown ^ 2) 5 0 q11EdgeS004G024082P04AtanH6 q11EdgeS004G024082P04AtanH5 q11EdgeS004G024082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b29c37c8c3f098e9 : q11EdgeS004G024082P04AtanH4 = N3.frac (13243544416073583080586215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanH4_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 4 2 = q11EdgeS004G024082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH4 = N3.frac (13243544416073583080586215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b29c37c8c3f098e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6071066631926426797969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6071066631926426797969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH5) = N3.frac (-6071066631926426797969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6071066631926426797969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243544416073583080586215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH5)) = N3.frac (13243544416073583080586215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243544416073583080586215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243544416073583080586215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH5)) = q11EdgeS004G024082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P04AtanDown ^ 2) 4 1 q11EdgeS004G024082P04AtanH5 q11EdgeS004G024082P04AtanH4 q11EdgeS004G024082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7f284b57d4e7a54 : q11EdgeS004G024082P04AtanH3 = N3.frac (144125845011609369709066723406274524016588081973279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanH3_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 3 3 = q11EdgeS004G024082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH3 = N3.frac (144125845011609369709066723406274524016588081973279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7f284b57d4e7a54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P04AtanH4 = N3.frac (13243544416073583080586215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b29c37c8c3f098e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6071066631926426797969 : Int) * (13243544416073583080586215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-80402440592859884728296433233927847049891397335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH4) = N3.frac (-80402440592859884728296433233927847049891397335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-80402440592859884728296433233927847049891397335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144125845011609369709066723406274524016588081973279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH4)) = N3.frac (144125845011609369709066723406274524016588081973279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144125845011609369709066723406274524016588081973279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144125845011609369709066723406274524016588081973279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH4)) = q11EdgeS004G024082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P04AtanDown ^ 2) 3 2 q11EdgeS004G024082P04AtanH4 q11EdgeS004G024082P04AtanH3 q11EdgeS004G024082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82ac0bbe5faf9d9c : q11EdgeS004G024082P04AtanH2 = N3.frac (1220050027849179432915493474001665786946170533100262267698393091720838153013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanH2_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 2 4 = q11EdgeS004G024082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH2 = N3.frac (1220050027849179432915493474001665786946170533100262267698393091720838153013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82ac0bbe5faf9d9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P04AtanH3 = N3.frac (144125845011609369709066723406274524016588081973279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7f284b57d4e7a54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6071066631926426797969 : Int) * (144125845011609369709066723406274524016588081973279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-874997608448181497146338802635348904455161486908334055976001154989470351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH3) = N3.frac (-874997608448181497146338802635348904455161486908334055976001154989470351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-874997608448181497146338802635348904455161486908334055976001154989470351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220050027849179432915493474001665786946170533100262267698393091720838153013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH3)) = N3.frac (1220050027849179432915493474001665786946170533100262267698393091720838153013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220050027849179432915493474001665786946170533100262267698393091720838153013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220050027849179432915493474001665786946170533100262267698393091720838153013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH3)) = q11EdgeS004G024082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P04AtanDown ^ 2) 2 3 q11EdgeS004G024082P04AtanH3 q11EdgeS004G024082P04AtanH2 q11EdgeS004G024082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e6b42c28151a882 : q11EdgeS004G024082P04AtanH1 = N3.frac (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanH1_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 1 5 = q11EdgeS004G024082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH1 = N3.frac (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e6b42c28151a882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P04AtanH2 = N3.frac (1220050027849179432915493474001665786946170533100262267698393091720838153013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82ac0bbe5faf9d9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6071066631926426797969 : Int) * (1220050027849179432915493474001665786946170533100262267698393091720838153013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7407005013356060996567060051009811058832130500713122556718801170565235889518502623331721659630597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH2) = N3.frac (-7407005013356060996567060051009811058832130500713122556718801170565235889518502623331721659630597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7407005013356060996567060051009811058832130500713122556718801170565235889518502623331721659630597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH2)) = N3.frac (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH2)) = q11EdgeS004G024082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P04AtanDown ^ 2) 1 4 q11EdgeS004G024082P04AtanH2 q11EdgeS004G024082P04AtanH1 q11EdgeS004G024082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cda1d16e0e54d3b3 : q11EdgeS004G024082P04AtanH0 = N3.frac (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanH0_exact : hsum (-q11EdgeS004G024082P04AtanDown ^ 2) 0 6 = q11EdgeS004G024082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge8 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (-6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P04AtanH0 = N3.frac (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cda1d16e0e54d3b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P04AtanH1 = N3.frac (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e6b42c28151a882
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6071066631926426797969 : Int) * (2459658021475295084169683010574822881307291592821220826732114255864098547387121332653189488752114683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14932747740128838481315022329615153095992544774182581604924728992438812330139158560299544428561299703886072720349159478827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH1) = N3.frac (-14932747740128838481315022329615153095992544774182581604924728992438812330139158560299544428561299703886072720349159478827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14932747740128838481315022329615153095992544774182581604924728992438812330139158560299544428561299703886072720349159478827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH1)) = N3.frac (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P04AtanDown ^ 2)) * q11EdgeS004G024082P04AtanH1)) = q11EdgeS004G024082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P04AtanDown ^ 2) 0 5 q11EdgeS004G024082P04AtanH1 q11EdgeS004G024082P04AtanH0 q11EdgeS004G024082P04AtanH1_exact hBridge33
theorem q11EdgeS004G024082P04AtanP0_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d98d7fbc3a61afd : q11EdgeS004G024082P04AtanP1 = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanP1_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP1 = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d98d7fbc3a61afd
  have hBridge2 : q11EdgeS004G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge10 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6071066631926426797969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04AtanP0 * (q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6071066631926426797969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6071066631926426797969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P04AtanP0 * (q11EdgeS004G024082P04AtanDown ^ 2)) = q11EdgeS004G024082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04AtanDown ^ 2) 0 q11EdgeS004G024082P04AtanP0 q11EdgeS004G024082P04AtanP1 q11EdgeS004G024082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c90d6e984fb7780 : q11EdgeS004G024082P04AtanP2 = N3.frac (36857850049290487800285815556873094342524961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanP2_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP2 = N3.frac (36857850049290487800285815556873094342524961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c90d6e984fb7780
  have hBridge2 : q11EdgeS004G024082P04AtanP1 = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d98d7fbc3a61afd
  have hBridge3 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge10 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6071066631926426797969 : Int) * (6071066631926426797969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36857850049290487800285815556873094342524961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04AtanP1 * (q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (36857850049290487800285815556873094342524961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36857850049290487800285815556873094342524961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36857850049290487800285815556873094342524961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P04AtanP1 * (q11EdgeS004G024082P04AtanDown ^ 2)) = q11EdgeS004G024082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04AtanDown ^ 2) 1 q11EdgeS004G024082P04AtanP1 q11EdgeS004G024082P04AtanP2 q11EdgeS004G024082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c107388da76c290 : q11EdgeS004G024082P04AtanP3 = N3.frac (223766463558795285711213542523101772233981842413510639929686604209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanP3_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP3 = N3.frac (223766463558795285711213542523101772233981842413510639929686604209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c107388da76c290
  have hBridge2 : q11EdgeS004G024082P04AtanP2 = N3.frac (36857850049290487800285815556873094342524961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c90d6e984fb7780
  have hBridge3 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge10 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36857850049290487800285815556873094342524961 : Int) * (6071066631926426797969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (223766463558795285711213542523101772233981842413510639929686604209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04AtanP2 * (q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (223766463558795285711213542523101772233981842413510639929686604209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223766463558795285711213542523101772233981842413510639929686604209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (223766463558795285711213542523101772233981842413510639929686604209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P04AtanP2 * (q11EdgeS004G024082P04AtanDown ^ 2)) = q11EdgeS004G024082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04AtanDown ^ 2) 2 q11EdgeS004G024082P04AtanP2 q11EdgeS004G024082P04AtanP3 q11EdgeS004G024082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dcba5f63003d7b58 : q11EdgeS004G024082P04AtanP4 = N3.frac (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanP4_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP4 = N3.frac (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcba5f63003d7b58
  have hBridge2 : q11EdgeS004G024082P04AtanP3 = N3.frac (223766463558795285711213542523101772233981842413510639929686604209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c107388da76c290
  have hBridge3 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge10 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223766463558795285711213542523101772233981842413510639929686604209 : Int) * (6071066631926426797969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04AtanP3 * (q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P04AtanP3 * (q11EdgeS004G024082P04AtanDown ^ 2)) = q11EdgeS004G024082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04AtanDown ^ 2) 3 q11EdgeS004G024082P04AtanP3 q11EdgeS004G024082P04AtanP4 q11EdgeS004G024082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bd21fba3fb6689f : q11EdgeS004G024082P04AtanP5 = N3.frac (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanP5_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP5 = N3.frac (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bd21fba3fb6689f
  have hBridge2 : q11EdgeS004G024082P04AtanP4 = N3.frac (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcba5f63003d7b58
  have hBridge3 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge10 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1358501110255982813969081281435914777063555883797201899758612346075135725922016908051521 : Int) * (6071066631926426797969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04AtanP4 * (q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P04AtanP4 * (q11EdgeS004G024082P04AtanDown ^ 2)) = q11EdgeS004G024082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04AtanDown ^ 2) 4 q11EdgeS004G024082P04AtanP4 q11EdgeS004G024082P04AtanP5 q11EdgeS004G024082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_760626ccd00a73bb : q11EdgeS004G024082P04AtanP6 = N3.frac (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanP6_exact : (q11EdgeS004G024082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P04AtanP6 = N3.frac (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_760626ccd00a73bb
  have hBridge2 : q11EdgeS004G024082P04AtanP5 = N3.frac (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bd21fba3fb6689f
  have hBridge3 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77917049687 : Int) * (-77917049687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6071066631926426797969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P04AtanDown ^ 2) = (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanDown) := pow_two q11EdgeS004G024082P04AtanDown
  have hBridge10 : (q11EdgeS004G024082P04AtanDown ^ 2) = N3.frac (6071066631926426797969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8247550759910100963608951617722772143319728141716266586625649974076555274246257433942394886220199494910160849 : Int) * (6071066631926426797969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P04AtanP5 * (q11EdgeS004G024082P04AtanDown ^ 2)) = N3.frac (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P04AtanP5 * (q11EdgeS004G024082P04AtanDown ^ 2)) = q11EdgeS004G024082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P04AtanDown ^ 2) 5 q11EdgeS004G024082P04AtanP5 q11EdgeS004G024082P04AtanP6 q11EdgeS004G024082P04AtanP5_exact hBridge19
def q11EdgeS004G024082P04AtanSeries : QI := ⟨((-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983 : Rat) / (45045 * 2 ^ 520)), ((-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G024082P04AtanShifted : QI := ⟨((8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G024082P04AtanPositive : QI := ⟨((14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G024082P04AtanValue : QI := ⟨((1097358886127 : Rat) / 1099511627776), ((1097358886129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f7e31757b7cdb46d : q11EdgeS004G024082P04AtanSeries.lo = N3.frac (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ce3541fa90fd962 : q11EdgeS004G024082P04AtanSeries.hi = N3.frac (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanSeries_exact : atser q11EdgeS004G024082P04AtanRatio = q11EdgeS004G024082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P04AtanRatio q11EdgeS004G024082P04AtanDown q11EdgeS004G024082P04AtanUp q11EdgeS004G024082P04AtanH0 q11EdgeS004G024082P04AtanP6 q11EdgeS004G024082P04AtanSeries
    q11EdgeS004G024082P04AtanDown_exact q11EdgeS004G024082P04AtanUp_exact q11EdgeS004G024082P04AtanH0_exact q11EdgeS004G024082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P04AtanDown = N3.frac (-77917049687) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P04AtanUp = N3.frac (-38958524843) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082P04AtanH0 = N3.frac (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cda1d16e0e54d3b3
  have hBridge7 : q11EdgeS004G024082P04AtanP6 = N3.frac (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_760626ccd00a73bb
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-77917049687 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77917049686 rfl
  have hBridge11 : q11EdgeS004G024082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-77917049687 : Int) * (8932563079831009424676444908660820991456438027379076890353309941420905197958215580831421604687116286221518418165220905069013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-695998961323454508905879841846643365821523884275331800449852301690603729689826854361499441943251311762268964076765160635593396085048931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanH0) = N3.frac (-695998961323454508905879841846643365821523884275331800449852301690603729689826854361499441943251311762268964076765160635593396085048931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082P04AtanDown) = N3.frac (77917049687) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-77917049687) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (77917049687 : Int) * (50071430213609658561597559029265932609596701433435152040081033952270976030870638144236959294465810302152471372724541147661816515681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) = N3.frac (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) / (13 : Rat)) = N3.frac (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-695998961323454508905879841846643365821523884275331800449852301690603729689826854361499441943251311762268964076765160635593396085048931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanH0) - (((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) / (13 : Rat))) = N3.frac (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-695998961323454508905879841846643365821523884275331800449852301690603729689826854361499441943251311762268964076765160635593396085048931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3901418115852976789767101956981229158278339758620270864599393337965431625885333558153908630048689005435530594998423169166641761324993691641847 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10938344491995528314263592335706321870380281312617641569080695696665730099477958194392756317786673848854086911300304724070963906575113456385460749587149063672273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanH0) + (((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) / (13 : Rat))) = N3.frac (-10938344491995528314263592335706321870380281312617641569080695696665730099477958194392756317786673848854086911300304724070963906575113456385460749587149063672273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38958524843 : Int) * 1099511627776 - (-77917049687 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G024082P04AtanUp - q11EdgeS004G024082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10938344491995528314263592335706321870380281312617641569080695696665730099477958194392756317786673848854086911300304724070963906575113456385460749587149063672273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanH0) + (((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P04AtanUp - q11EdgeS004G024082P04AtanDown)) = N3.frac (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082P04AtanSeries.lo = N3.frac (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7e31757b7cdb46d
  have hBridge53 : q11EdgeS004G024082P04AtanSeries.hi = N3.frac (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ce3541fa90fd962
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanH0) - (((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) / (13 : Rat))) = q11EdgeS004G024082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082P04AtanDown * q11EdgeS004G024082P04AtanH0) + (((-q11EdgeS004G024082P04AtanDown) * q11EdgeS004G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P04AtanUp - q11EdgeS004G024082P04AtanDown)) = q11EdgeS004G024082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_75eba5f04b963425 : q11EdgeS004G024082P04AtanShifted.lo = N3.frac (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_621ddffe797b2451 : q11EdgeS004G024082P04AtanShifted.hi = N3.frac (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanShifted_exact : atanS q11EdgeS004G024082P04AtanReduced = q11EdgeS004G024082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P04AtanReduced q11EdgeS004G024082P04AtanRatio q11EdgeS004G024082P04AtanIndex q11EdgeS004G024082P04AtanSeries q11EdgeS004G024082P04AtanShifted
    q11EdgeS004G024082P04AtanIndex_exact q11EdgeS004G024082P04AtanRatio_exact q11EdgeS004G024082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P04AtanSeries.lo = N3.frac (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7e31757b7cdb46d
  have hBridge9 : q11EdgeS004G024082P04AtanSeries.hi = N3.frac (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ce3541fa90fd962
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10938344491995555351091135196835474956396843192535708437975222935142821773273790294833923703148231855440893148715112392297987245647675781212866731793432141671983 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G024082P04AtanSeries.lo) = N3.frac (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10938344491854909150814608465643737823164248136375195965744352071175279374231633324417619975428354660441591915459410319958600145246788002320987208775527222694353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G024082P04AtanSeries.hi) = N3.frac (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P04AtanShifted.lo = N3.frac (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75eba5f04b963425
  have hBridge21 : q11EdgeS004G024082P04AtanShifted.hi = N3.frac (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_621ddffe797b2451
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G024082P04AtanSeries.lo) = q11EdgeS004G024082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G024082P04AtanSeries.hi) = q11EdgeS004G024082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b6cbb44a702c74fd : q11EdgeS004G024082P04AtanPositive.lo = N3.frac (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca3a200cb9ae447a : q11EdgeS004G024082P04AtanPositive.hi = N3.frac (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P04AtanPositive_exact : atanP q11EdgeS004G024082P04AtanMagnitude = q11EdgeS004G024082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P04AtanMagnitude q11EdgeS004G024082P04AtanReduced q11EdgeS004G024082P04AtanShifted q11EdgeS004G024082P04AtanPositive
    q11EdgeS004G024082P04AtanReduced_exact q11EdgeS004G024082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P04AtanMagnitude = N3.frac (7482643261733223631699) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (7482643261733223631699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657376807783223631698 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P04AtanShifted.lo = N3.frac (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75eba5f04b963425
  have hBridge24 : q11EdgeS004G024082P04AtanShifted.hi = N3.frac (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_621ddffe797b2451
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8445254302223153322155518633015561621247191295419521151190457186855995900342939856140464312770825175479635994040119118999428829422454645111045324256956184817410603398327607551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P04AtanShifted.hi) = N3.frac (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8445254302209740255250388329013559974200312965483701224836352027047358281789278149819147581883607567654048570452081658428725012381610451984650994900511965505896826757227044609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P04AtanShifted.lo) = N3.frac (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P04AtanPositive.lo = N3.frac (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cbb44a702c74fd
  have hBridge46 : q11EdgeS004G024082P04AtanPositive.hi = N3.frac (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca3a200cb9ae447a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P04AtanShifted.hi) = q11EdgeS004G024082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P04AtanShifted.lo) = q11EdgeS004G024082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P04AtanValue_exact : atanI q11EdgeS004G024082P04AtanArgument = q11EdgeS004G024082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P04AtanArgument q11EdgeS004G024082P04AtanMagnitude q11EdgeS004G024082P04AtanPositive q11EdgeS004G024082P04AtanValue
    q11EdgeS004G024082P04AtanMagnitude_exact q11EdgeS004G024082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P04AtanArgument = N3.frac (7482643261733223631699) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (7482643261733223631699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7482643261733223631699 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P04AtanPositive.lo = N3.frac (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cbb44a702c74fd
  have hBridge10 : q11EdgeS004G024082P04AtanPositive.hi = N3.frac (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca3a200cb9ae447a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1097358886127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5766839506407011195644383721992670370660279880273585933874098328312934789462928560762017049446445160933446617635859942557908678620361723105242080884767928143018649228970819584 rfl
  have hInt13 : (14716118676237343607817449994849836835682241518512405406697325139816621253841761796468141634929062176007040831957733975410800386037277450296058447721658759326074316333818404609 : Int) * 1099511627776 < ((1097358886127 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8978148486861159857830029267367250010499584216127399410353387639276099896441927971709673081435590114952722451016734397303110453490579029903476271641576263856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P04AtanPositive.lo) = N3.frac (1097358886127) 1099511627776 := root129_rdn_cert (1097358886127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1097358886129 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5769674620528484010875841264859248748140193751805408508286306896778075533466789222296764017813308979944269726470512383046755296438527088244266110703025735977612876039151681535 rfl
  have hInt17 : (14716118676250756674796305238818179337996491913395024934957229620107263799116560932627403539245804066494986706200181612360935048421384615121757872738657682402631684737550688511 : Int) * 1099511627776 ≤ (1097358886129 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8975313372739687042598571724500671633019670344595576835941179070810959152438067310174926113068726295941899342182081956814263835672413664764452241823318456022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G024082P04AtanPositive.hi) = N3.frac (1097358886129) 1099511627776 := root129_rup_cert (1097358886129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P04AtanValue.lo = N3.frac (1097358886127) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082P04AtanValue.hi = N3.frac (1097358886129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1097358886127 : Int) * 1099511627776 = (1097358886127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P04AtanPositive.lo) = q11EdgeS004G024082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1097358886129 : Int) * 1099511627776 = (1097358886129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P04AtanPositive.hi) = q11EdgeS004G024082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P04 : EV := ⟨⟨((79835851421 : Rat) / 1099511627776), ((79835851425 : Rat) / 1099511627776)⟩, ⟨((227344520887 : Rat) / 549755813888), ((454689041775 : Rat) / 1099511627776)⟩, ⟨((1097358886127 : Rat) / 1099511627776), ((1097358886129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082P04AtU_exact : edge q11EdgeS004G024082P04U q11EdgeS004G024082Y = q11EdgeS004G024082P04 := by
  refine q11Edge082_exact q11EdgeS004G024082P04U q11EdgeS004G024082Y q11EdgeS004G024082P04LogArgument q11EdgeS004G024082P04AtanArgument q11EdgeS004G024082P04LogValue q11EdgeS004G024082P04AtanValue q11EdgeS004G024082P04
    q11EdgeS004G024082P04LogArgument_exact q11EdgeS004G024082P04AtanArgument_exact q11EdgeS004G024082P04LogValue_exact q11EdgeS004G024082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P04U = N3.frac (7482643261733223631699) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (7482643261733223631699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7482643261733223631699 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P04LogValue.lo = N3.frac (227344520887) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G024082P04LogValue.hi = N3.frac (454689041775) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (227344520887 : Int) * (549755813888 : Int) = (227344520887 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) = N3.frac (227344520887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (454689041775 : Int) * (1099511627776 : Int) = (454689041775 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) = N3.frac (454689041775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P04AtanValue.lo = N3.frac (1097358886127) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082P04AtanValue.hi = N3.frac (1097358886129) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((227344520887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-322411293001 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) - (1 : Rat)) = N3.frac (-322411293001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7482643261733223631699 : Int) * (-322411293001 : Int) * (3236949491826923613447457341440000 : Int) = (-2412488689080628695415963600438699 : Int) * 5887976825446319005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2412488689080628695415963600438699) (3236949491826923613447457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (1097358886127 : Int) * (10115467161959136292023304192 : Int) = (8273514095582111155236953125 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.lo) = N3.frac (8273514095582111155236953125) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2412488689080628695415963600438699 : Int) * 10115467161959136292023304192 + (8273514095582111155236953125 : Int) * 3236949491826923613447457341440000) * (3236949491826923613447457341440000 : Int) = (235035821505646874259861399561301 : Int) * 3236949491826923613447457341440000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.lo)) = N3.frac (235035821505646874259861399561301) (3236949491826923613447457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((454689041775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-644822586001 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) - (1 : Rat)) = N3.frac (-644822586001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7482643261733223631699 : Int) * (-644822586001 : Int) * (6473898983653847226894914682880000 : Int) = (-4824977378153774747570193977245699 : Int) * 5887976825446319005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4824977378153774747570193977245699) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (1097358886129 : Int) * (10115467161959136292023304192 : Int) = (8273514095597190112905546875 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.hi) = N3.frac (8273514095597190112905546875) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4824977378153774747570193977245699 : Int) * 10115467161959136292023304192 + (8273514095597190112905546875 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (470071643028426924689356022754301 : Int) * 6473898983653847226894914682880000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.hi)) = N3.frac (470071643028426924689356022754301) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3236949491826923613447457341440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (79835851421 : Int) * 3236949491826923613447457341440000 ≤ (235035821505646874259861399561301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2567454442598960750356088620056576 rfl
  have hInt80 : (235035821505646874259861399561301 : Int) * 1099511627776 < ((79835851421 : Int)+1) * 3236949491826923613447457341440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 669495049227962863091368721383423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.lo))) = N3.frac (79835851421) 1099511627776 := root129_rdn_cert (79835851421 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((79835851425 : Int)-1) * 6473898983653847226894914682880000 < (470071643028426924689356022754301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4551338353482778236207030993944575 rfl
  have hInt84 : (470071643028426924689356022754301 : Int) * 1099511627776 ≤ (79835851425 : Int) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1922560630171068990687883688935424 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.hi))) = N3.frac (79835851425) 1099511627776 := root129_rup_cert (79835851425 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P04.g.lo = N3.frac (79835851421) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (79835851421 : Int) * 1099511627776 = (79835851421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.lo))) = q11EdgeS004G024082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P04.g.hi = N3.frac (79835851425) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (79835851425 : Int) * 1099511627776 = (79835851425 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P04AtanValue.hi))) = q11EdgeS004G024082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P04.l.lo = N3.frac (227344520887) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (227344520887 : Int) * 549755813888 = (227344520887 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.lo) = q11EdgeS004G024082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P04.l.hi = N3.frac (454689041775) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (454689041775 : Int) * 1099511627776 = (454689041775 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P04LogValue.hi) = q11EdgeS004G024082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P04.a.lo = N3.frac (1097358886127) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1097358886127 : Int) * 1099511627776 = (1097358886127 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082P04AtanValue.lo = q11EdgeS004G024082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P04.a.hi = N3.frac (1097358886129) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1097358886129 : Int) * 1099511627776 = (1097358886129 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082P04AtanValue.hi = q11EdgeS004G024082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P04_exact : edge (q11EdgeS004G024082X - pinnedEdge 4) q11EdgeS004G024082Y = q11EdgeS004G024082P04 := by
  rw [q11EdgeS004G024082P04U_exact]
  exact q11EdgeS004G024082P04AtU_exact

end Li2Lean.P0.Q11Data
end
