/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082F03U : Rat := ((7401916041435663989349 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082F03LogArgument : Rat := ((54825377329049139839837260606233485585443801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082F03AtanArgument : Rat := ((7401916041435663989349 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082F03U_exact : q11EdgeS002G007082X + frequencyEdge 3 = q11EdgeS002G007082F03U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 2 + (7 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (7401916041435663989349 : Int) * 1255646916662387005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G007082X + frequencyEdge 3) = N3.frac (7401916041435663989349) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082F03U = N3.frac (7401916041435663989349) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7401916041435663989349 : Int) * 1255646916662387005000 = (7401916041435663989349 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X + frequencyEdge 3) = q11EdgeS002G007082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082F03LogArgument_exact : q11EdgeS002G007082F03U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082F03LogArgument := by
  have hBridge1 : q11EdgeS002G007082F03U = N3.frac (7401916041435663989349) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7401916041435663989349 : Int) * (7401916041435663989349 : Int) * (1576649179323759456492209704392870025000000 : Int) = (54788361084462610223686635606233485585443801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082F03U * q11EdgeS002G007082F03U) = N3.frac (54788361084462610223686635606233485585443801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03U ^ 2) = (q11EdgeS002G007082F03U * q11EdgeS002G007082F03U) := pow_two q11EdgeS002G007082F03U
  have hBridge8 : (q11EdgeS002G007082F03U ^ 2) = N3.frac (54788361084462610223686635606233485585443801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54788361084462610223686635606233485585443801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (54825377329049139839837260606233485585443801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082F03U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (54825377329049139839837260606233485585443801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082F03LogArgument = N3.frac (54825377329049139839837260606233485585443801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54825377329049139839837260606233485585443801 : Int) * 1576649179323759456492209704392870025000000 = (54825377329049139839837260606233485585443801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082F03U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082F03AtanArgument_exact : q11EdgeS002G007082F03U / q11EdgeS002G007082Y = q11EdgeS002G007082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G007082F03U = N3.frac (7401916041435663989349) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7401916041435663989349 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (7401916041435663989349 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082F03U / q11EdgeS002G007082Y) = N3.frac (7401916041435663989349) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082F03AtanArgument = N3.frac (7401916041435663989349) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7401916041435663989349 : Int) * 192396061775000000000 = (7401916041435663989349 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082F03U / q11EdgeS002G007082Y) = q11EdgeS002G007082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082F03LogK : Int := 5
def q11EdgeS002G007082F03LogDown : Rat := ((597401643199 : Rat) / 549755813888)
def q11EdgeS002G007082F03LogUp : Rat := ((1194803286399 : Rat) / 1099511627776)
def q11EdgeS002G007082F03LogY : Rat := ((47645829311 : Rat) / 1147157457087)
theorem q11EdgeS002G007082F03LogK_exact : logRed q11EdgeS002G007082F03LogArgument = q11EdgeS002G007082F03LogK := by
  have hBridge1 : q11EdgeS002G007082F03LogArgument = N3.frac (54825377329049139839837260606233485585443801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-202399702278761001795393655441784174003799 : Int) * 54825377329049139839837260606233485585443801 + (7038116147994152030819000565059366849128579 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082F03LogArgument.num = (54825377329049139839837260606233485585443801 : Int) ∧ q11EdgeS002G007082F03LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (-202399702278761001795393655441784174003799) (7038116147994152030819000565059366849128579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54825377329049139839837260606233485585443801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54825377329049139839837260606233485585443801 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54825377329049139839837260606233485585443801 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50452773738360302607750710540571840800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54825377329049139839837260606233485585443801 : Int) * 1 * (50452773738360302607750710540571840800000000 : Int) = (54825377329049139839837260606233485585443801 : Int) * 1576649179323759456492209704392870025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082F03LogArgument / pow2z (5 : Int)) = N3.frac (54825377329049139839837260606233485585443801) (50452773738360302607750710540571840800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50452773738360302607750710540571840800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50452773738360302607750710540571840799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54825377329049139839837260606233485585443801 : Int) * 3 ≤ (4 : Int) * 50452773738360302607750710540571840800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37334962966293790911491060343586906443668597 rfl
  have hBridge42 : (q11EdgeS002G007082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50452773738360302607750710540571840800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50452773738360302607750710540571840799999999 rfl
  have hInt45 : (2 : Int) * 50452773738360302607750710540571840800000000 ≤ (54825377329049139839837260606233485585443801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63570584510426814304010360737556775156331403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G007082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54825377329049139839837260606233485585443801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G007082F03LogDown_exact : rdn (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK) = q11EdgeS002G007082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogArgument = N3.frac (54825377329049139839837260606233485585443801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50452773738360302607750710540571840800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54825377329049139839837260606233485585443801 : Int) * 1 * (50452773738360302607750710540571840800000000 : Int) = (54825377329049139839837260606233485585443801 : Int) * 1576649179323759456492209704392870025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK) = N3.frac (54825377329049139839837260606233485585443801) (50452773738360302607750710540571840800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50452773738360302607750710540571840800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194803286398 : Int) * 50452773738360302607750710540571840800000000 ≤ (54825377329049139839837260606233485585443801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8629160029799879501645806313084530478616576 rfl
  have hInt18 : (54825377329049139839837260606233485585443801 : Int) * 1099511627776 < ((1194803286398 : Int)+1) * 50452773738360302607750710540571840800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41823613708560423106104904227487310321383423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK)) = N3.frac (1194803286398) 1099511627776 := root129_rdn_cert (1194803286398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F03LogDown = N3.frac (597401643199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194803286398 : Int) * 549755813888 = (597401643199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK)) = q11EdgeS002G007082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F03LogUp_exact : rup (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK) = q11EdgeS002G007082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogArgument = N3.frac (54825377329049139839837260606233485585443801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50452773738360302607750710540571840800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54825377329049139839837260606233485585443801 : Int) * 1 * (50452773738360302607750710540571840800000000 : Int) = (54825377329049139839837260606233485585443801 : Int) * 1576649179323759456492209704392870025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK) = N3.frac (54825377329049139839837260606233485585443801) (50452773738360302607750710540571840800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50452773738360302607750710540571840800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194803286399 : Int)-1) * 50452773738360302607750710540571840800000000 < (54825377329049139839837260606233485585443801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8629160029799879501645806313084530478616575 rfl
  have hInt18 : (54825377329049139839837260606233485585443801 : Int) * 1099511627776 ≤ (1194803286399 : Int) * 50452773738360302607750710540571840800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41823613708560423106104904227487310321383424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK)) = N3.frac (1194803286399) 1099511627776 := root129_rup_cert (1194803286399 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F03LogUp = N3.frac (1194803286399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194803286399 : Int) * 1099511627776 = (1194803286399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082F03LogArgument / pow2z q11EdgeS002G007082F03LogK)) = q11EdgeS002G007082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F03LogY_exact : logCoordinate q11EdgeS002G007082F03LogDown = q11EdgeS002G007082F03LogY := by
  have hBridge1 : q11EdgeS002G007082F03LogDown = N3.frac (597401643199) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((597401643199 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (47645829311 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082F03LogDown - (1 : Rat)) = N3.frac (47645829311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((597401643199 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1147157457087 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082F03LogDown + (1 : Rat)) = N3.frac (1147157457087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47645829311 : Int) * 549755813888 * (1147157457087 : Int) = (47645829311 : Int) * 549755813888 * (1147157457087 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082F03LogDown - (1 : Rat)) / (q11EdgeS002G007082F03LogDown + (1 : Rat))) = N3.frac (47645829311) (1147157457087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082F03LogDown = ((q11EdgeS002G007082F03LogDown - (1 : Rat)) / (q11EdgeS002G007082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082F03LogDown = N3.frac (47645829311) (1147157457087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt23 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47645829311 : Int) * 1147157457087 = (47645829311 : Int) * 1147157457087 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082F03LogDown = q11EdgeS002G007082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082F03LogH0 : Rat := ((506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516 : Rat) / 506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955)
def q11EdgeS002G007082F03LogH1 : Rat := ((128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041 : Rat) / 384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195)
def q11EdgeS002G007082F03LogH2 : Rat := ((58565679374546067490423998086478083893069812770633362185906657723899034656 : Rat) / 292467538755040593124460096791185918262626095761136577928634377187102026155)
def q11EdgeS002G007082F03LogH3 : Rat := ((6358383078028858802844024927890894349523153002685 : Rat) / 44448959678204987985245387727625838434412383193199)
def q11EdgeS002G007082F03LogH4 : Rat := ((536892728530001156755324 : Rat) / 4825224181617811570593753)
def q11EdgeS002G007082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F03LogP1 : Rat := ((2270125050732946734721 : Rat) / 1315970231350312246525569)
def q11EdgeS002G007082F03LogP2 : Rat := ((5153467745965263986148904638038175946947841 : Rat) / 1731777649800194337087482638738669029912170773761)
def q11EdgeS002G007082F03LogP3 : Rat := ((11699016228259999561714713609808262299614658369175352187050687361 : Rat) / 2278967834454861764606182572398851311137346200736129178664683458600795009)
def q11EdgeS002G007082F03LogP4 : Rat := ((26558229808704298661988748201377352407376466042446765270631060340898480370563574561281 : Rat) / 2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121)
def q11EdgeS002G007082F03LogP5 : Rat := ((60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601 : Rat) / 3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849)
def q11EdgeS002G007082F03LogP6 : Rat := ((136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321 : Rat) / 5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081)
theorem q11EdgeS002G007082F03LogH6_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 6 0 = q11EdgeS002G007082F03LogH6 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082F03LogH5_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 5 1 = q11EdgeS002G007082F03LogH5 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2270125050732946734721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1315970231350312246525569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH6)) = q11EdgeS002G007082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 5 0 q11EdgeS002G007082F03LogH6 q11EdgeS002G007082F03LogH5 q11EdgeS002G007082F03LogH6_exact hBridge32
theorem q11EdgeS002G007082F03LogH4_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 4 2 = q11EdgeS002G007082F03LogH4 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH4 = N3.frac (536892728530001156755324) (4825224181617811570593753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14475672544853434711781259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2270125050732946734721 : Int) * (1 : Int) * (14475672544853434711781259 : Int) = (2270125050732946734721 : Int) * 1315970231350312246525569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH5) = N3.frac (2270125050732946734721) (14475672544853434711781259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14475672544853434711781259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4825224181617811570593753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14475672544853434711781259 + (2270125050732946734721 : Int) * 9) * (4825224181617811570593753 : Int) = (536892728530001156755324 : Int) * 9 * 14475672544853434711781259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH5)) = N3.frac (536892728530001156755324) (4825224181617811570593753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4825224181617811570593753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4825224181617811570593753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (536892728530001156755324 : Int) * 4825224181617811570593753 = (536892728530001156755324 : Int) * 4825224181617811570593753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH5)) = q11EdgeS002G007082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 4 1 q11EdgeS002G007082F03LogH5 q11EdgeS002G007082F03LogH4 q11EdgeS002G007082F03LogH5_exact hBridge32
theorem q11EdgeS002G007082F03LogH3_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 3 3 = q11EdgeS002G007082F03LogH3 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH3 = N3.frac (6358383078028858802844024927890894349523153002685) (44448959678204987985245387727625838434412383193199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F03LogH4 = N3.frac (536892728530001156755324) (4825224181617811570593753) := rfl
  have hInt19 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4825224181617811570593753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6349851382600712569320769675375119776344626170457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2270125050732946734721 : Int) * (536892728530001156755324 : Int) * (6349851382600712569320769675375119776344626170457 : Int) = (1218813632592319074750750359396367596932404604 : Int) * 1315970231350312246525569 * 4825224181617811570593753 := rfl
  have hBridge23 : ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH4) = N3.frac (1218813632592319074750750359396367596932404604) (6349851382600712569320769675375119776344626170457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6349851382600712569320769675375119776344626170457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44448959678204987985245387727625838434412383193199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6349851382600712569320769675375119776344626170457 + (1218813632592319074750750359396367596932404604 : Int) * 7) * (44448959678204987985245387727625838434412383193199 : Int) = (6358383078028858802844024927890894349523153002685 : Int) * 7 * 6349851382600712569320769675375119776344626170457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH4)) = N3.frac (6358383078028858802844024927890894349523153002685) (44448959678204987985245387727625838434412383193199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44448959678204987985245387727625838434412383193199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44448959678204987985245387727625838434412383193199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6358383078028858802844024927890894349523153002685 : Int) * 44448959678204987985245387727625838434412383193199 = (6358383078028858802844024927890894349523153002685 : Int) * 44448959678204987985245387727625838434412383193199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH4)) = q11EdgeS002G007082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 3 2 q11EdgeS002G007082F03LogH4 q11EdgeS002G007082F03LogH3 q11EdgeS002G007082F03LogH4_exact hBridge32
theorem q11EdgeS002G007082F03LogH2_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 2 4 = q11EdgeS002G007082F03LogH2 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH2 = N3.frac (58565679374546067490423998086478083893069812770633362185906657723899034656) (292467538755040593124460096791185918262626095761136577928634377187102026155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F03LogH3 = N3.frac (6358383078028858802844024927890894349523153002685) (44448959678204987985245387727625838434412383193199) := rfl
  have hInt19 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44448959678204987985245387727625838434412383193199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58493507751008118624892019358237183652525219152227315585726875437420405231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2270125050732946734721 : Int) * (6358383078028858802844024927890894349523153002685 : Int) * (58493507751008118624892019358237183652525219152227315585726875437420405231 : Int) = (14434324707589773106395745648180048108918723681209320035956457295725885 : Int) * 1315970231350312246525569 * 44448959678204987985245387727625838434412383193199 := rfl
  have hBridge23 : ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH3) = N3.frac (14434324707589773106395745648180048108918723681209320035956457295725885) (58493507751008118624892019358237183652525219152227315585726875437420405231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58493507751008118624892019358237183652525219152227315585726875437420405231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292467538755040593124460096791185918262626095761136577928634377187102026155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58493507751008118624892019358237183652525219152227315585726875437420405231 + (14434324707589773106395745648180048108918723681209320035956457295725885 : Int) * 5) * (292467538755040593124460096791185918262626095761136577928634377187102026155 : Int) = (58565679374546067490423998086478083893069812770633362185906657723899034656 : Int) * 5 * 58493507751008118624892019358237183652525219152227315585726875437420405231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH3)) = N3.frac (58565679374546067490423998086478083893069812770633362185906657723899034656) (292467538755040593124460096791185918262626095761136577928634377187102026155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292467538755040593124460096791185918262626095761136577928634377187102026155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292467538755040593124460096791185918262626095761136577928634377187102026155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58565679374546067490423998086478083893069812770633362185906657723899034656 : Int) * 292467538755040593124460096791185918262626095761136577928634377187102026155 = (58565679374546067490423998086478083893069812770633362185906657723899034656 : Int) * 292467538755040593124460096791185918262626095761136577928634377187102026155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH3)) = q11EdgeS002G007082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 2 3 q11EdgeS002G007082F03LogH3 q11EdgeS002G007082F03LogH2 q11EdgeS002G007082F03LogH3_exact hBridge32
theorem q11EdgeS002G007082F03LogH1_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 1 5 = q11EdgeS002G007082F03LogH1 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH1 = N3.frac (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041) (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F03LogH2 = N3.frac (58565679374546067490423998086478083893069812770633362185906657723899034656) (292467538755040593124460096791185918262626095761136577928634377187102026155) := rfl
  have hInt19 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292467538755040593124460096791185918262626095761136577928634377187102026155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2270125050732946734721 : Int) * (58565679374546067490423998086478083893069812770633362185906657723899034656 : Int) * (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) = (132951415861350883653292710905963524854961367141778922855080009594025221987030104215799217490976 : Int) * 1315970231350312246525569 * 292467538755040593124460096791185918262626095761136577928634377187102026155 := rfl
  have hBridge23 : ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH2) = N3.frac (132951415861350883653292710905963524854961367141778922855080009594025221987030104215799217490976) (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 + (132951415861350883653292710905963524854961367141778922855080009594025221987030104215799217490976 : Int) * 3) * (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) = (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041 : Int) * 3 * 384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH2)) = N3.frac (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041) (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041 : Int) * 384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 = (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041 : Int) * 384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH2)) = q11EdgeS002G007082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 1 4 q11EdgeS002G007082F03LogH2 q11EdgeS002G007082F03LogH1 q11EdgeS002G007082F03LogH2_exact hBridge32
theorem q11EdgeS002G007082F03LogH0_exact : hsum (q11EdgeS002G007082F03LogY ^ 2) 0 6 = q11EdgeS002G007082F03LogH0 := by
  have hBridge1 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt2 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge6 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge8 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F03LogH0 = N3.frac (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516) (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F03LogH1 = N3.frac (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041) (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195) := rfl
  have hInt19 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2270125050732946734721 : Int) * (128425809628503744978804943110615628575569055549145372462508230513417528585441265371668072188910041 : Int) * (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) = (291542647598326823316309402350368641756595020683530695777916086208226251299298236779146104474347578246537575618960233561 : Int) * 1315970231350312246525569 * 384878574637927182285454951199128995152142282546010780618959451511470510090362705802356818914257195 := rfl
  have hBridge23 : ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH1) = N3.frac (291542647598326823316309402350368641756595020683530695777916086208226251299298236779146104474347578246537575618960233561) (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 + (291542647598326823316309402350368641756595020683530695777916086208226251299298236779146104474347578246537575618960233561 : Int) * 1) * (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) = (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516 : Int) * 1 * 506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH1)) = N3.frac (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516) (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516 : Int) * 506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 = (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516 : Int) * 506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F03LogY ^ 2) * q11EdgeS002G007082F03LogH1)) = q11EdgeS002G007082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 0 5 q11EdgeS002G007082F03LogH1 q11EdgeS002G007082F03LogH0 q11EdgeS002G007082F03LogH1_exact hBridge32
theorem q11EdgeS002G007082F03LogP0_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F03LogP0 := by
  have hBridge1 : q11EdgeS002G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082F03LogP1_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F03LogP1 := by
  have hBridge1 : q11EdgeS002G007082F03LogP1 = N3.frac (2270125050732946734721) (1315970231350312246525569) := rfl
  have hBridge2 : q11EdgeS002G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt4 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge8 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge10 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2270125050732946734721 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1 * 1315970231350312246525569 := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogP0 * (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2270125050732946734721 : Int) * 1315970231350312246525569 = (2270125050732946734721 : Int) * 1315970231350312246525569 := rfl
  have hBridge19 : (q11EdgeS002G007082F03LogP0 * (q11EdgeS002G007082F03LogY ^ 2)) = q11EdgeS002G007082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 0 q11EdgeS002G007082F03LogP0 q11EdgeS002G007082F03LogP1 q11EdgeS002G007082F03LogP0_exact hBridge19
theorem q11EdgeS002G007082F03LogP2_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F03LogP2 := by
  have hBridge1 : q11EdgeS002G007082F03LogP2 = N3.frac (5153467745965263986148904638038175946947841) (1731777649800194337087482638738669029912170773761) := rfl
  have hBridge2 : q11EdgeS002G007082F03LogP1 = N3.frac (2270125050732946734721) (1315970231350312246525569) := rfl
  have hBridge3 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt4 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge8 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge10 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge9.trans hBridge8
  have hInt11 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1731777649800194337087482638738669029912170773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2270125050732946734721 : Int) * (2270125050732946734721 : Int) * (1731777649800194337087482638738669029912170773761 : Int) = (5153467745965263986148904638038175946947841 : Int) * 1315970231350312246525569 * 1315970231350312246525569 := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogP1 * (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (5153467745965263986148904638038175946947841) (1731777649800194337087482638738669029912170773761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1731777649800194337087482638738669029912170773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1731777649800194337087482638738669029912170773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5153467745965263986148904638038175946947841 : Int) * 1731777649800194337087482638738669029912170773761 = (5153467745965263986148904638038175946947841 : Int) * 1731777649800194337087482638738669029912170773761 := rfl
  have hBridge19 : (q11EdgeS002G007082F03LogP1 * (q11EdgeS002G007082F03LogY ^ 2)) = q11EdgeS002G007082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 1 q11EdgeS002G007082F03LogP1 q11EdgeS002G007082F03LogP2 q11EdgeS002G007082F03LogP1_exact hBridge19
theorem q11EdgeS002G007082F03LogP3_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F03LogP3 := by
  have hBridge1 : q11EdgeS002G007082F03LogP3 = N3.frac (11699016228259999561714713609808262299614658369175352187050687361) (2278967834454861764606182572398851311137346200736129178664683458600795009) := rfl
  have hBridge2 : q11EdgeS002G007082F03LogP2 = N3.frac (5153467745965263986148904638038175946947841) (1731777649800194337087482638738669029912170773761) := rfl
  have hBridge3 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt4 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge8 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge10 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge9.trans hBridge8
  have hInt11 : (1731777649800194337087482638738669029912170773761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2278967834454861764606182572398851311137346200736129178664683458600795009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5153467745965263986148904638038175946947841 : Int) * (2270125050732946734721 : Int) * (2278967834454861764606182572398851311137346200736129178664683458600795009 : Int) = (11699016228259999561714713609808262299614658369175352187050687361 : Int) * 1731777649800194337087482638738669029912170773761 * 1315970231350312246525569 := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogP2 * (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (11699016228259999561714713609808262299614658369175352187050687361) (2278967834454861764606182572398851311137346200736129178664683458600795009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2278967834454861764606182572398851311137346200736129178664683458600795009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2278967834454861764606182572398851311137346200736129178664683458600795009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11699016228259999561714713609808262299614658369175352187050687361 : Int) * 2278967834454861764606182572398851311137346200736129178664683458600795009 = (11699016228259999561714713609808262299614658369175352187050687361 : Int) * 2278967834454861764606182572398851311137346200736129178664683458600795009 := rfl
  have hBridge19 : (q11EdgeS002G007082F03LogP2 * (q11EdgeS002G007082F03LogY ^ 2)) = q11EdgeS002G007082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 2 q11EdgeS002G007082F03LogP2 q11EdgeS002G007082F03LogP3 q11EdgeS002G007082F03LogP2_exact hBridge19
theorem q11EdgeS002G007082F03LogP4_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F03LogP4 := by
  have hBridge1 : q11EdgeS002G007082F03LogP4 = N3.frac (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281) (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121) := rfl
  have hBridge2 : q11EdgeS002G007082F03LogP3 = N3.frac (11699016228259999561714713609808262299614658369175352187050687361) (2278967834454861764606182572398851311137346200736129178664683458600795009) := rfl
  have hBridge3 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt4 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge8 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge10 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge9.trans hBridge8
  have hInt11 : (2278967834454861764606182572398851311137346200736129178664683458600795009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11699016228259999561714713609808262299614658369175352187050687361 : Int) * (2270125050732946734721 : Int) * (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 : Int) = (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281 : Int) * 2278967834454861764606182572398851311137346200736129178664683458600795009 * 1315970231350312246525569 := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogP3 * (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281) (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281 : Int) * 2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 = (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281 : Int) * 2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 := rfl
  have hBridge19 : (q11EdgeS002G007082F03LogP3 * (q11EdgeS002G007082F03LogY ^ 2)) = q11EdgeS002G007082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 3 q11EdgeS002G007082F03LogP3 q11EdgeS002G007082F03LogP4 q11EdgeS002G007082F03LogP3_exact hBridge19
theorem q11EdgeS002G007082F03LogP5_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F03LogP5 := by
  have hBridge1 : q11EdgeS002G007082F03LogP5 = N3.frac (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601) (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849) := rfl
  have hBridge2 : q11EdgeS002G007082F03LogP4 = N3.frac (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281) (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121) := rfl
  have hBridge3 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt4 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge8 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge10 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge9.trans hBridge8
  have hInt11 : (2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26558229808704298661988748201377352407376466042446765270631060340898480370563574561281 : Int) * (2270125050732946734721 : Int) * (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 : Int) = (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601 : Int) * 2999053828347484537289259359993212949237472331527356732095787933855614364340488616641741446085121 * 1315970231350312246525569 := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogP4 * (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601) (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601 : Int) * 3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 = (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601 : Int) * 3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 := rfl
  have hBridge19 : (q11EdgeS002G007082F03LogP4 * (q11EdgeS002G007082F03LogY ^ 2)) = q11EdgeS002G007082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 4 q11EdgeS002G007082F03LogP4 q11EdgeS002G007082F03LogP5 q11EdgeS002G007082F03LogP4_exact hBridge19
theorem q11EdgeS002G007082F03LogP6_exact : (q11EdgeS002G007082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F03LogP6 := by
  have hBridge1 : q11EdgeS002G007082F03LogP6 = N3.frac (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321) (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081) := rfl
  have hBridge2 : q11EdgeS002G007082F03LogP5 = N3.frac (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601) (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849) := rfl
  have hBridge3 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hInt4 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge8 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge10 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge9.trans hBridge8
  have hInt11 : (3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60290502791862104253521884278230194476904912545179454512321293378512959352093115548062244250282729064937601 : Int) * (2270125050732946734721 : Int) * (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 : Int) = (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321 : Int) * 3946665560322478858864990252008010902094551463552100077893493204515182664267581843785443196932178413122101054769276958849 * 1315970231350312246525569 := rfl
  have hBridge15 : (q11EdgeS002G007082F03LogP5 * (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321) (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321 : Int) * 5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 = (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321 : Int) * 5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 := rfl
  have hBridge19 : (q11EdgeS002G007082F03LogP5 * (q11EdgeS002G007082F03LogY ^ 2)) = q11EdgeS002G007082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03LogY ^ 2) 5 q11EdgeS002G007082F03LogP5 q11EdgeS002G007082F03LogP6 q11EdgeS002G007082F03LogP5_exact hBridge19
def q11EdgeS002G007082F03LogPositive : QI := ⟨((3902003329269 : Rat) / 1099511627776), ((3902003329271 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082F03LogPositive_exact : logPos q11EdgeS002G007082F03LogArgument q11EdgeS002G007082F03LogK = q11EdgeS002G007082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082F03LogArgument q11EdgeS002G007082F03LogK q11EdgeS002G007082F03LogDown q11EdgeS002G007082F03LogUp q11EdgeS002G007082F03LogY q11EdgeS002G007082F03LogH0 q11EdgeS002G007082F03LogP6 q11EdgeS002G007082F03LogPositive
    q11EdgeS002G007082F03LogDown_exact q11EdgeS002G007082F03LogUp_exact q11EdgeS002G007082F03LogY_exact q11EdgeS002G007082F03LogH0_exact q11EdgeS002G007082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03LogDown = N3.frac (597401643199) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082F03LogUp = N3.frac (1194803286399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082F03LogY = N3.frac (47645829311) (1147157457087) := rfl
  have hBridge7 : q11EdgeS002G007082F03LogH0 = N3.frac (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516) (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955) := rfl
  have hBridge8 : q11EdgeS002G007082F03LogP6 = N3.frac (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321) (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (597401643199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597401643198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1147157457087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147157457086 rfl
  have hInt15 : (0 : Int) * 1147157457087 ≤ (47645829311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47645829311 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G007082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47645829311 : Int) * (506780289555649780377656725076711767743890699509869707358776210665656668165638968189244356377437243928916172937676169952516 : Int) * (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) = (24145967174347645471568469441156262267070491831887643436665771971223255301149001753594895350029429215851410993015876234549804310996476 : Int) * 1147157457087 * 506488746908051453554340415674361399102134104489186176662998294579448441914339669952465210272962896350669635362057209718955 := rfl
  have hBridge21 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0) = N3.frac (24145967174347645471568469441156262267070491831887643436665771971223255301149001753594895350029429215851410993015876234549804310996476) (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24145967174347645471568469441156262267070491831887643436665771971223255301149001753594895350029429215851410993015876234549804310996476 : Int) * (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) = (48291934348695290943136938882312524534140983663775286873331543942446510602298003507189790700058858431702821986031752469099608621992952 : Int) * 1 * 581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) = N3.frac (48291934348695290943136938882312524534140983663775286873331543942446510602298003507189790700058858431702821986031752469099608621992952) (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5957985249869918105816730044519355623770677514811342748019666471087120376979007221082105117467915259328668574912234893705106053429602009971102209309443994047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47645829311 : Int) * (136866980709090826167614243827130484394437535343507400730149452320743242218638903397899828429481271094785807666211786222565144321 : Int) * (5957985249869918105816730044519355623770677514811342748019666471087120376979007221082105117467915259328668574912234893705106053429602009971102209309443994047 : Int) = (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * 1147157457087 * 5193694390479882217114838744957366958003731644194871929403072880194033412801261435001416176665965788128708081392036220380859976623476886839310081 := rfl
  have hBridge31 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) = N3.frac (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831) (5957985249869918105816730044519355623770677514811342748019666471087120376979007221082105117467915259328668574912234893705106053429602009971102209309443994047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1147157457087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47645829311 : Int) * (47645829311 : Int) * (1315970231350312246525569 : Int) = (2270125050732946734721 : Int) * 1147157457087 * 1147157457087 := rfl
  have hBridge36 : (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) = N3.frac (2270125050732946734721) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G007082F03LogY ^ 2) = (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogY) := pow_two q11EdgeS002G007082F03LogY
  have hBridge38 : (q11EdgeS002G007082F03LogY ^ 2) = N3.frac (2270125050732946734721) (1315970231350312246525569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1315970231350312246525569 - (2270125050732946734721 : Int) * 1) * (1315970231350312246525569 : Int) = (1313700106299579299790848 : Int) * 1 * 1315970231350312246525569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2)) = N3.frac (1313700106299579299790848) (1315970231350312246525569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5957985249869918105816730044519355623770677514811342748019666471087120376979007221082105117467915259328668574912234893705106053429602009971102209309443994047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1315970231350312246525569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5947707379409467977080214515787682632559546871583681009747220278011229428199221337395717899729676647816469407527242681058018596174638383658206096195084877824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1313700106299579299790848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * 1315970231350312246525569 * (5947707379409467977080214515787682632559546871583681009747220278011229428199221337395717899729676647816469407527242681058018596174638383658206096195084877824 : Int) = (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * 5957985249869918105816730044519355623770677514811342748019666471087120376979007221082105117467915259328668574912234893705106053429602009971102209309443994047 * (1313700106299579299790848 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))) = N3.frac (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831) (5947707379409467977080214515787682632559546871583681009747220278011229428199221337395717899729676647816469407527242681058018596174638383658206096195084877824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5947707379409467977080214515787682632559546871583681009747220278011229428199221337395717899729676647816469407527242681058018596174638383658206096195084877824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * (2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 : Int) = (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * 1 * 5947707379409467977080214515787682632559546871583681009747220278011229428199221337395717899729676647816469407527242681058018596174638383658206096195084877824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2)))) = N3.frac (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831) (2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G007082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G007082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G007082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G007082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1194803286399 : Int) * 549755813888 - (597401643199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G007082F03LogUp - q11EdgeS002G007082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194803286398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (597401643199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1194803286398 : Int) = (1 : Int) * 1099511627776 * (597401643199 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G007082F03LogUp - q11EdgeS002G007082F03LogDown) / q11EdgeS002G007082F03LogDown) = N3.frac (1) (1194803286398) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((48291934348695290943136938882312524534140983663775286873331543942446510602298003507189790700058858431702821986031752469099608621992952 : Int) * 2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 - (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * 581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085) * (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) = (95161678930939960316502151201779276115616996517433959975308755321963247626671639793225905040752868839639102627737254398280779439274630484076881418747702915009 : Int) * 581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 * 2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) = N3.frac (95161678930939960316502151201779276115616996517433959975308755321963247626671639793225905040752868839639102627737254398280779439274630484076881418747702915009) (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G007082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((95161678930939960316502151201779276115616996517433959975308755321963247626671639793225905040752868839639102627737254398280779439274630484076881418747702915009 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120) * (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 : Int) = (77499378342303211044720961275747386407890716892745247973002104736552398928967106058817635752333211690043001604707072575073076219246272983381341969402944191472373141368812029 : Int) * 1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogK : Rat) * L2.lo)) = N3.frac (77499378342303211044720961275747386407890716892745247973002104736552398928967106058817635752333211690043001604707072575073076219246272983381341969402944191472373141368812029) (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((48291934348695290943136938882312524534140983663775286873331543942446510602298003507189790700058858431702821986031752469099608621992952 : Int) * 2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 + (6521140801177271249578120537479794450382120006828283367253977576794265343405998134040553141227249842853482694169602028336760322896446992831 : Int) * 581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085) * (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) = (95161678930939965337780568108278138290769810376875686769541160579741440412234373924810219463371432050865021372719633395462453949868192303382330049011887394879 : Int) * 581022342946221439265551239016550978856635684300672765510837066974777810717478122063436852783566865326736531131563081266211079742984085 * 2973853689704733988540107257893841316279773435791840504873610139005614714099610668697858949864838323908234703763621340529009298087319191829103048097542438912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) = N3.frac (95161678930939965337780568108278138290769810376875686769541160579741440412234373924810219463371432050865021372719633395462453949868192303382330049011887394879) (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194803286398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((95161678930939965337780568108278138290769810376875686769541160579741440412234373924810219463371432050865021372719633395462453949868192303382330049011887394879 : Int) * 1194803286398 + (1 : Int) * 1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120) * (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) = (95161678931898226570881105977751261937869342789127605260417821120669538435751007148707069446036887661770590493797740181619976883909549176596652505532905312319 : Int) * 1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 * 1194803286398 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogUp - q11EdgeS002G007082F03LogDown) / q11EdgeS002G007082F03LogDown)) = N3.frac (95161678931898226570881105977751261937869342789127605260417821120669538435751007148707069446036887661770590493797740181619976883909549176596652505532905312319) (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G007082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((95161678931898226570881105977751261937869342789127605260417821120669538435751007148707069446036887661770590493797740181619976883909549176596652505532905312319 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120) * (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 : Int) = (77499378342321488523131751206637538361591584597959544119756324357497482237777551212493992501484933059965160157726601909272267298374154792101703945751883931492763143954943491 : Int) * 1144933670536322585587941294289128906767712772779858594376339903517161664928350107448675695697962754704670360948994216103668579763617888854204673517553838981120 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogUp - q11EdgeS002G007082F03LogDown) / q11EdgeS002G007082F03LogDown)) + ((q11EdgeS002G007082F03LogK : Rat) * L2.hi)) = N3.frac (77499378342321488523131751206637538361591584597959544119756324357497482237777551212493992501484933059965160157726601909272267298374154792101703945751883931492763143954943491) (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902003329269 : Int) * 21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 ≤ (77499378342303211044720961275747386407890716892745247973002104736552398928967106058817635752333211690043001604707072575073076219246272983381341969402944191472373141368812029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5117660035701627751382596802230328261538468409241842158499969911977736749209771536092884292536609192342067527051232291372690269718810887474529141244705200085078765159317504 rfl
  have hInt114 : (77499378342303211044720961275747386407890716892745247973002104736552398928967106058817635752333211690043001604707072575073076219246272983381341969402944191472373141368812029 : Int) * 1099511627776 < ((3902003329269 : Int)+1) * 21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16720216675882894221043651639258489082511228947551725391707929248734727868106476546042806314495456288932925624594317789950334094058690959872819520512837199914921234840682495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogK : Rat) * L2.lo))) = N3.frac (3902003329269) 1099511627776 := root129_rdn_cert (3902003329269 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902003329271 : Int)-1) * 21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 < (77499378342321488523131751206637538361591584597959544119756324357497482237777551212493992501484933059965160157726601909272267298374154792101703945751883931492763143954943491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3376083363205440293977867622369148861289250276304869030218323125365905281755003399050064321021740753130572538139771044405011879005577251486327401040425973919332191506006015 rfl
  have hInt118 : (77499378342321488523131751206637538361591584597959544119756324357497482237777551212493992501484933059965160157726601909272267298374154792101703945751883931492763143954943491 : Int) * 1099511627776 ≤ (3902003329271 : Int) * 21837876711584521972426248441488817344049697356793567550207899160712464617316248082135690607032065481274993151645550081323024363777501847347348661757542400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18461793348379081678448380819119668482760447080488698519989576035346559335561244683085626286010324728144420613505779036918012484771924595861021260717116426080667808493993984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogUp - q11EdgeS002G007082F03LogDown) / q11EdgeS002G007082F03LogDown)) + ((q11EdgeS002G007082F03LogK : Rat) * L2.hi))) = N3.frac (3902003329271) 1099511627776 := root129_rup_cert (3902003329271 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G007082F03LogPositive.lo = N3.frac (3902003329269) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G007082F03LogPositive.hi = N3.frac (3902003329271) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902003329269 : Int) * 1099511627776 = (3902003329269 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogK : Rat) * L2.lo))) = q11EdgeS002G007082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902003329271 : Int) * 1099511627776 = (3902003329271 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F03LogY * q11EdgeS002G007082F03LogP6) / ((1 : Rat) - (q11EdgeS002G007082F03LogY ^ 2))))) + ((q11EdgeS002G007082F03LogUp - q11EdgeS002G007082F03LogDown) / q11EdgeS002G007082F03LogDown)) + ((q11EdgeS002G007082F03LogK : Rat) * L2.hi))) = q11EdgeS002G007082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G007082F03LogValue : QI := ⟨((3902003329269 : Rat) / 1099511627776), ((3902003329271 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082F03LogValue_exact : logI q11EdgeS002G007082F03LogArgument = q11EdgeS002G007082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082F03LogArgument q11EdgeS002G007082F03LogK q11EdgeS002G007082F03LogPositive q11EdgeS002G007082F03LogValue q11EdgeS002G007082F03LogK_exact q11EdgeS002G007082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03LogArgument = N3.frac (54825377329049139839837260606233485585443801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (54825377329049139839837260606233485585443801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54825377329049139839837260606233485585443800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F03LogPositive.lo = N3.frac (3902003329269) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082F03LogPositive.hi = N3.frac (3902003329271) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082F03LogValue.lo = N3.frac (3902003329269) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082F03LogValue.hi = N3.frac (3902003329271) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902003329269 : Int) * 1099511627776 = (3902003329269 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082F03LogPositive.lo = q11EdgeS002G007082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902003329271 : Int) * 1099511627776 = (3902003329271 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082F03LogPositive.hi = q11EdgeS002G007082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082F03AtanMagnitude : Rat := ((7401916041435663989349 : Rat) / 192396061775000000000)
def q11EdgeS002G007082F03AtanReduced : Rat := ((192396061775000000000 : Rat) / 7401916041435663989349)
def q11EdgeS002G007082F03AtanRatio : Rat := ((192396061775000000000 : Rat) / 7401916041435663989349)
def q11EdgeS002G007082F03AtanDown : Rat := ((7144829321 : Rat) / 274877906944)
def q11EdgeS002G007082F03AtanUp : Rat := ((28579317285 : Rat) / 1099511627776)
def q11EdgeS002G007082F03AtanIndex : Nat := 0
theorem q11EdgeS002G007082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082F03AtanArgument = q11EdgeS002G007082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082F03AtanArgument = N3.frac (7401916041435663989349) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (7401916041435663989349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7401916041435663989349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082F03AtanMagnitude = N3.frac (7401916041435663989349) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7401916041435663989349 : Int) * 192396061775000000000 = (7401916041435663989349 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082F03AtanArgument = q11EdgeS002G007082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082F03AtanMagnitude = q11EdgeS002G007082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G007082F03AtanMagnitude = N3.frac (7401916041435663989349) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (7401916041435663989349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7209519979660663989348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (7401916041435663989349 : Int) = (192396061775000000000 : Int) * 1 * (7401916041435663989349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082F03AtanMagnitude) = N3.frac (192396061775000000000) (7401916041435663989349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082F03AtanReduced = N3.frac (192396061775000000000) (7401916041435663989349) := rfl
  have hInt14 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 7401916041435663989349 = (192396061775000000000 : Int) * 7401916041435663989349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082F03AtanMagnitude) = q11EdgeS002G007082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082F03AtanIndex_exact : atIdx q11EdgeS002G007082F03AtanReduced = q11EdgeS002G007082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G007082F03AtanReduced = N3.frac (192396061775000000000) (7401916041435663989349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7401916041435663989349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7401916041435663989348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 7401916041435663989349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5862747547235663989348 rfl
  have hBridge13 : q11EdgeS002G007082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082F03AtanIndex]
theorem q11EdgeS002G007082F03AtanRatio_exact : (q11EdgeS002G007082F03AtanReduced - (q11EdgeS002G007082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082F03AtanReduced * ((q11EdgeS002G007082F03AtanIndex : Rat) / 4)) = q11EdgeS002G007082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G007082F03AtanReduced = N3.frac (192396061775000000000) (7401916041435663989349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 7401916041435663989349) * (7401916041435663989349 : Int) = (192396061775000000000 : Int) * 7401916041435663989349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082F03AtanReduced - ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (7401916041435663989349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7401916041435663989349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082F03AtanReduced * ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082F03AtanReduced * ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (7401916041435663989349 : Int) = (192396061775000000000 : Int) * 7401916041435663989349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F03AtanReduced - ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F03AtanReduced * ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (7401916041435663989349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082F03AtanRatio = N3.frac (192396061775000000000) (7401916041435663989349) := rfl
  have hInt35 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7401916041435663989349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 7401916041435663989349 = (192396061775000000000 : Int) * 7401916041435663989349 := rfl
  have hBridge38 : ((q11EdgeS002G007082F03AtanReduced - ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F03AtanReduced * ((q11EdgeS002G007082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082F03AtanDown_exact : rdn q11EdgeS002G007082F03AtanRatio = q11EdgeS002G007082F03AtanDown := by
  have hBridge1 : q11EdgeS002G007082F03AtanRatio = N3.frac (192396061775000000000) (7401916041435663989349) := rfl
  have hInt2 : 0 < (7401916041435663989349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28579317284 : Int) * 7401916041435663989349 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2202969837581732391884 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((28579317284 : Int)+1) * 7401916041435663989349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5198946203853931597464 rfl
  have hBridge5 : (rdn q11EdgeS002G007082F03AtanRatio) = N3.frac (28579317284) 1099511627776 := root129_rdn_cert (28579317284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28579317284 : Int) * 274877906944 = (7144829321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082F03AtanRatio) = q11EdgeS002G007082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082F03AtanUp_exact : rup q11EdgeS002G007082F03AtanRatio = q11EdgeS002G007082F03AtanUp := by
  have hBridge1 : q11EdgeS002G007082F03AtanRatio = N3.frac (192396061775000000000) (7401916041435663989349) := rfl
  have hInt2 : 0 < (7401916041435663989349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28579317285 : Int)-1) * 7401916041435663989349 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202969837581732391883 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (28579317285 : Int) * 7401916041435663989349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5198946203853931597465 rfl
  have hBridge5 : (rup q11EdgeS002G007082F03AtanRatio) = N3.frac (28579317285) 1099511627776 := root129_rup_cert (28579317285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F03AtanUp = N3.frac (28579317285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28579317285 : Int) * 1099511627776 = (28579317285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082F03AtanRatio) = q11EdgeS002G007082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082F03AtanH0 : Rat := ((1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G007082F03AtanH1 : Rat := ((5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G007082F03AtanH2 : Rat := ((42683957662356128166085195437785399380042880603368163939310822325606819 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G007082F03AtanH3 : Rat := ((564893252084732157272499960034840640345364330655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G007082F03AtanH4 : Rat := ((830677063710821565721127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G007082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F03AtanP1 : Rat := ((51048586026221321041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G007082F03AtanP2 : Rat := ((2605958135276518725077753729135189323681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G007082F03AtanP3 : Rat := ((133030478049394664802233372727690216035000119612555164871921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G007082F03AtanP4 : Rat := ((6791017802813870667268864281251492614718261641100193242542647666135326187389761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G007082F03AtanP5 : Rat := ((346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G007082F03AtanP6 : Rat := ((17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G007082F03AtanH6_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 6 0 = q11EdgeS002G007082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082F03AtanH5_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 5 1 = q11EdgeS002G007082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51048586026221321041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH6)) = q11EdgeS002G007082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F03AtanDown ^ 2) 5 0 q11EdgeS002G007082F03AtanH6 q11EdgeS002G007082F03AtanH5 q11EdgeS002G007082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a7c939a25e2d512 : q11EdgeS002G007082F03AtanH4 = N3.frac (830677063710821565721127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanH4_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 4 2 = q11EdgeS002G007082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH4 = N3.frac (830677063710821565721127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6a7c939a25e2d512
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51048586026221321041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-51048586026221321041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH5) = N3.frac (-51048586026221321041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-51048586026221321041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830677063710821565721127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH5)) = N3.frac (830677063710821565721127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830677063710821565721127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830677063710821565721127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH5)) = q11EdgeS002G007082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F03AtanDown ^ 2) 4 1 q11EdgeS002G007082F03AtanH5 q11EdgeS002G007082F03AtanH4 q11EdgeS002G007082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa1fb2e29597e57c : q11EdgeS002G007082F03AtanH3 = N3.frac (564893252084732157272499960034840640345364330655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanH3_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 3 3 = q11EdgeS002G007082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH3 = N3.frac (564893252084732157272499960034840640345364330655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aa1fb2e29597e57c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F03AtanH4 = N3.frac (830677063710821565721127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6a7c939a25e2d512
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51048586026221321041 : Int) * (830677063710821565721127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-42404889546850803797326266737061951743333207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH4) = N3.frac (-42404889546850803797326266737061951743333207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-42404889546850803797326266737061951743333207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564893252084732157272499960034840640345364330655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH4)) = N3.frac (564893252084732157272499960034840640345364330655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564893252084732157272499960034840640345364330655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564893252084732157272499960034840640345364330655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH4)) = q11EdgeS002G007082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F03AtanDown ^ 2) 3 2 q11EdgeS002G007082F03AtanH4 q11EdgeS002G007082F03AtanH3 q11EdgeS002G007082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce65acedac931263 : q11EdgeS002G007082F03AtanH2 = N3.frac (42683957662356128166085195437785399380042880603368163939310822325606819) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanH2_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 2 4 = q11EdgeS002G007082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH2 = N3.frac (42683957662356128166085195437785399380042880603368163939310822325606819) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ce65acedac931263
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F03AtanH3 = N3.frac (564893252084732157272499960034840640345364330655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aa1fb2e29597e57c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51048586026221321041 : Int) * (564893252084732157272499960034840640345364330655 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-4119571682097053733471292010739121399671232387220574151459261830265 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH3) = N3.frac (-4119571682097053733471292010739121399671232387220574151459261830265) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-4119571682097053733471292010739121399671232387220574151459261830265 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42683957662356128166085195437785399380042880603368163939310822325606819 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH3)) = N3.frac (42683957662356128166085195437785399380042880603368163939310822325606819) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42683957662356128166085195437785399380042880603368163939310822325606819 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42683957662356128166085195437785399380042880603368163939310822325606819 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH3)) = q11EdgeS002G007082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F03AtanDown ^ 2) 2 3 q11EdgeS002G007082F03AtanH3 q11EdgeS002G007082F03AtanH2 q11EdgeS002G007082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c64c494962892032 : q11EdgeS002G007082F03AtanH1 = N3.frac (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanH1_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 1 5 = q11EdgeS002G007082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH1 = N3.frac (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c64c494962892032
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F03AtanH2 = N3.frac (42683957662356128166085195437785399380042880603368163939310822325606819) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ce65acedac931263
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-51048586026221321041 : Int) * (42683957662356128166085195437785399380042880603368163939310822325606819 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-2178955684666375528478514299749258087527865173375278347165355706790848014393380636137778579 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH2) = N3.frac (-2178955684666375528478514299749258087527865173375278347165355706790848014393380636137778579) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-2178955684666375528478514299749258087527865173375278347165355706790848014393380636137778579 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH2)) = N3.frac (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH2)) = q11EdgeS002G007082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F03AtanDown ^ 2) 1 4 q11EdgeS002G007082F03AtanH2 q11EdgeS002G007082F03AtanH1 q11EdgeS002G007082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b94929adf0c6eefa : q11EdgeS002G007082F03AtanH0 = N3.frac (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanH0_exact : hsum (-q11EdgeS002G007082F03AtanDown ^ 2) 0 6 = q11EdgeS002G007082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge8 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (-51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F03AtanH0 = N3.frac (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b94929adf0c6eefa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F03AtanH1 = N3.frac (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c64c494962892032
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-51048586026221321041 : Int) * (5375596021838376892220218103101009087088348694104696423332245430588775783360815523688031294061 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-274416575963029489958263062280170923221462654832593207409040886418557401654485531757793712471764656636828157637501 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH1) = N3.frac (-274416575963029489958263062280170923221462654832593207409040886418557401654485531757793712471764656636828157637501) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-274416575963029489958263062280170923221462654832593207409040886418557401654485531757793712471764656636828157637501 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH1)) = N3.frac (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F03AtanDown ^ 2)) * q11EdgeS002G007082F03AtanH1)) = q11EdgeS002G007082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F03AtanDown ^ 2) 0 5 q11EdgeS002G007082F03AtanH1 q11EdgeS002G007082F03AtanH0 q11EdgeS002G007082F03AtanH1_exact hBridge33
theorem q11EdgeS002G007082F03AtanP0_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c7a6d5da0c50386 : q11EdgeS002G007082F03AtanP1 = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanP1_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP1 = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c7a6d5da0c50386
  have hBridge2 : q11EdgeS002G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge10 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51048586026221321041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03AtanP0 * (q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51048586026221321041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (51048586026221321041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F03AtanP0 * (q11EdgeS002G007082F03AtanDown ^ 2)) = q11EdgeS002G007082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03AtanDown ^ 2) 0 q11EdgeS002G007082F03AtanP0 q11EdgeS002G007082F03AtanP1 q11EdgeS002G007082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba5342b8d9a3474c : q11EdgeS002G007082F03AtanP2 = N3.frac (2605958135276518725077753729135189323681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanP2_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP2 = N3.frac (2605958135276518725077753729135189323681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ba5342b8d9a3474c
  have hBridge2 : q11EdgeS002G007082F03AtanP1 = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c7a6d5da0c50386
  have hBridge3 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge10 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51048586026221321041 : Int) * (51048586026221321041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2605958135276518725077753729135189323681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03AtanP1 * (q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (2605958135276518725077753729135189323681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2605958135276518725077753729135189323681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2605958135276518725077753729135189323681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F03AtanP1 * (q11EdgeS002G007082F03AtanDown ^ 2)) = q11EdgeS002G007082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03AtanDown ^ 2) 1 q11EdgeS002G007082F03AtanP1 q11EdgeS002G007082F03AtanP2 q11EdgeS002G007082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36950a3f4db787bb : q11EdgeS002G007082F03AtanP3 = N3.frac (133030478049394664802233372727690216035000119612555164871921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanP3_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP3 = N3.frac (133030478049394664802233372727690216035000119612555164871921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_36950a3f4db787bb
  have hBridge2 : q11EdgeS002G007082F03AtanP2 = N3.frac (2605958135276518725077753729135189323681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ba5342b8d9a3474c
  have hBridge3 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge10 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2605958135276518725077753729135189323681 : Int) * (51048586026221321041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (133030478049394664802233372727690216035000119612555164871921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03AtanP2 * (q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (133030478049394664802233372727690216035000119612555164871921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133030478049394664802233372727690216035000119612555164871921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (133030478049394664802233372727690216035000119612555164871921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F03AtanP2 * (q11EdgeS002G007082F03AtanDown ^ 2)) = q11EdgeS002G007082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03AtanDown ^ 2) 2 q11EdgeS002G007082F03AtanP2 q11EdgeS002G007082F03AtanP3 q11EdgeS002G007082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ef62d882c6d8f61 : q11EdgeS002G007082F03AtanP4 = N3.frac (6791017802813870667268864281251492614718261641100193242542647666135326187389761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanP4_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP4 = N3.frac (6791017802813870667268864281251492614718261641100193242542647666135326187389761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4ef62d882c6d8f61
  have hBridge2 : q11EdgeS002G007082F03AtanP3 = N3.frac (133030478049394664802233372727690216035000119612555164871921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_36950a3f4db787bb
  have hBridge3 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge10 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133030478049394664802233372727690216035000119612555164871921 : Int) * (51048586026221321041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6791017802813870667268864281251492614718261641100193242542647666135326187389761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03AtanP3 * (q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (6791017802813870667268864281251492614718261641100193242542647666135326187389761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6791017802813870667268864281251492614718261641100193242542647666135326187389761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6791017802813870667268864281251492614718261641100193242542647666135326187389761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F03AtanP3 * (q11EdgeS002G007082F03AtanDown ^ 2)) = q11EdgeS002G007082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03AtanDown ^ 2) 3 q11EdgeS002G007082F03AtanP3 q11EdgeS002G007082F03AtanP4 q11EdgeS002G007082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea260435b4675df2 : q11EdgeS002G007082F03AtanP5 = N3.frac (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanP5_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP5 = N3.frac (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea260435b4675df2
  have hBridge2 : q11EdgeS002G007082F03AtanP4 = N3.frac (6791017802813870667268864281251492614718261641100193242542647666135326187389761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4ef62d882c6d8f61
  have hBridge3 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge10 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6791017802813870667268864281251492614718261641100193242542647666135326187389761 : Int) * (51048586026221321041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03AtanP4 * (q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F03AtanP4 * (q11EdgeS002G007082F03AtanDown ^ 2)) = q11EdgeS002G007082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03AtanDown ^ 2) 4 q11EdgeS002G007082F03AtanP4 q11EdgeS002G007082F03AtanP5 q11EdgeS002G007082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ddd3a1c6155c325 : q11EdgeS002G007082F03AtanP6 = N3.frac (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanP6_exact : (q11EdgeS002G007082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G007082F03AtanP6 = N3.frac (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5ddd3a1c6155c325
  have hBridge2 : q11EdgeS002G007082F03AtanP5 = N3.frac (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea260435b4675df2
  have hBridge3 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7144829321 : Int) * (7144829321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51048586026221321041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F03AtanDown ^ 2) = (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanDown) := pow_two q11EdgeS002G007082F03AtanDown
  have hBridge10 : (q11EdgeS002G007082F03AtanDown ^ 2) = N3.frac (51048586026221321041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346671856512544376753680939318104789352963150267172409615280895512258030102902101638747448977261201 : Int) * (51048586026221321041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F03AtanP5 * (q11EdgeS002G007082F03AtanDown ^ 2)) = N3.frac (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F03AtanP5 * (q11EdgeS002G007082F03AtanDown ^ 2)) = q11EdgeS002G007082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F03AtanDown ^ 2) 5 q11EdgeS002G007082F03AtanP5 q11EdgeS002G007082F03AtanP6 q11EdgeS002G007082F03AtanP5_exact hBridge19
def q11EdgeS002G007082F03AtanSeries : QI := ⟨((8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Rat) / (6435 * 2 ^ 494)), ((8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G007082F03AtanShifted : QI := ⟨((8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Rat) / (6435 * 2 ^ 494)), ((8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G007082F03AtanPositive : QI := ⟨((9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509 : Rat) / (122737884521484375 * 2 ^ 494)), ((9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS002G007082F03AtanValue : QI := ⟨((1698535942561 : Rat) / 1099511627776), ((1698535942563 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b8348381add6bea2 : q11EdgeS002G007082F03AtanSeries.lo = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95fa0874917a7fbd : q11EdgeS002G007082F03AtanSeries.hi = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanSeries_exact : atser q11EdgeS002G007082F03AtanRatio = q11EdgeS002G007082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082F03AtanRatio q11EdgeS002G007082F03AtanDown q11EdgeS002G007082F03AtanUp q11EdgeS002G007082F03AtanH0 q11EdgeS002G007082F03AtanP6 q11EdgeS002G007082F03AtanSeries
    q11EdgeS002G007082F03AtanDown_exact q11EdgeS002G007082F03AtanUp_exact q11EdgeS002G007082F03AtanH0_exact q11EdgeS002G007082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03AtanDown = N3.frac (7144829321) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082F03AtanUp = N3.frac (28579317285) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082F03AtanH0 = N3.frac (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b94929adf0c6eefa
  have hBridge7 : q11EdgeS002G007082F03AtanP6 = N3.frac (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5ddd3a1c6155c325
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7144829321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7144829321 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (7144829321 : Int) * (1218725150124991171139924540035912881171432971025192163082241286307433459904040467758871068548030312980818225292479619 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (8707583186853163734426661847376028746395243118966936396449411276806106404578866180414137168420567876982156966640892182626108699 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanH0) = N3.frac (8707583186853163734426661847376028746395243118966936396449411276806106404578866180414137168420567876982156966640892182626108699) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7144829321 : Int) * (17697108090050475741021594993958578984639089036548399156871146384534353764519480743244778354259539528464319060334230241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) = N3.frac (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) / (13 : Rat)) = N3.frac (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((8707583186853163734426661847376028746395243118966936396449411276806106404578866180414137168420567876982156966640892182626108699 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanH0) - ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) / (13 : Rat))) = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((8707583186853163734426661847376028746395243118966936396449411276806106404578866180414137168420567876982156966640892182626108699 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (126442816778698947444450294407022072988943771951060642931624645307104191708525515490030165065659683266930380924575176285861696361 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8553042989586083355478164197415005162586702161469160378241138390813674241674237377838924594429594321857180612533074503414831333566891368071743684331527 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanH0) + ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) / (13 : Rat))) = N3.frac (8553042989586083355478164197415005162586702161469160378241138390813674241674237377838924594429594321857180612533074503414831333566891368071743684331527) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28579317285 : Int) * 274877906944 - (7144829321 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G007082F03AtanUp - q11EdgeS002G007082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((8553042989586083355478164197415005162586702161469160378241138390813674241674237377838924594429594321857180612533074503414831333566891368071743684331527 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanH0) + ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F03AtanUp - q11EdgeS002G007082F03AtanDown)) = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082F03AtanSeries.lo = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8348381add6bea2
  have hBridge52 : q11EdgeS002G007082F03AtanSeries.hi = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_95fa0874917a7fbd
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanH0) - ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) / (13 : Rat))) = q11EdgeS002G007082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanH0) + ((q11EdgeS002G007082F03AtanDown * q11EdgeS002G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F03AtanUp - q11EdgeS002G007082F03AtanDown)) = q11EdgeS002G007082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9acb4016dbb241c5 : q11EdgeS002G007082F03AtanShifted.lo = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fe130ce95cc6d95 : q11EdgeS002G007082F03AtanShifted.hi = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanShifted_exact : atanS q11EdgeS002G007082F03AtanReduced = q11EdgeS002G007082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082F03AtanReduced q11EdgeS002G007082F03AtanRatio q11EdgeS002G007082F03AtanIndex q11EdgeS002G007082F03AtanSeries q11EdgeS002G007082F03AtanShifted
    q11EdgeS002G007082F03AtanIndex_exact q11EdgeS002G007082F03AtanRatio_exact q11EdgeS002G007082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03AtanSeries.lo = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8348381add6bea2
  have hBridge5 : q11EdgeS002G007082F03AtanSeries.hi = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_95fa0874917a7fbd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082F03AtanSeries.lo) = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082F03AtanSeries.hi) = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082F03AtanShifted.lo = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9acb4016dbb241c5
  have hBridge17 : q11EdgeS002G007082F03AtanShifted.hi = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fe130ce95cc6d95
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082F03AtanSeries.lo) = q11EdgeS002G007082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082F03AtanSeries.hi) = q11EdgeS002G007082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6f423859236b58c3 : q11EdgeS002G007082F03AtanPositive.lo = N3.frac (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_046151569dbc04f8 : q11EdgeS002G007082F03AtanPositive.hi = N3.frac (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F03AtanPositive_exact : atanP q11EdgeS002G007082F03AtanMagnitude = q11EdgeS002G007082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082F03AtanMagnitude q11EdgeS002G007082F03AtanReduced q11EdgeS002G007082F03AtanShifted q11EdgeS002G007082F03AtanPositive
    q11EdgeS002G007082F03AtanReduced_exact q11EdgeS002G007082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03AtanMagnitude = N3.frac (7401916041435663989349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (7401916041435663989349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7209519979660663989348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082F03AtanShifted.lo = N3.frac (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9acb4016dbb241c5
  have hBridge24 : q11EdgeS002G007082F03AtanShifted.hi = N3.frac (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fe130ce95cc6d95
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (8553042989885424615692066939218838679627297948897364036226603460760003165304791862255546395172252844183136999373618940313155996287038258406472344258567 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F03AtanShifted.hi) = N3.frac (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (8553042989586083355352985808804093204616696370006208525982084056582124205171928978984891444638154061522050749118071416980570256451561943548740604934137 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F03AtanShifted.lo) = N3.frac (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082F03AtanPositive.lo = N3.frac (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f423859236b58c3
  have hBridge46 : q11EdgeS002G007082F03AtanPositive.hi = N3.frac (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_046151569dbc04f8
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F03AtanShifted.hi) = q11EdgeS002G007082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F03AtanShifted.lo) = q11EdgeS002G007082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082F03AtanValue_exact : atanI q11EdgeS002G007082F03AtanArgument = q11EdgeS002G007082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082F03AtanArgument q11EdgeS002G007082F03AtanMagnitude q11EdgeS002G007082F03AtanPositive q11EdgeS002G007082F03AtanValue
    q11EdgeS002G007082F03AtanMagnitude_exact q11EdgeS002G007082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03AtanArgument = N3.frac (7401916041435663989349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (7401916041435663989349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7401916041435663989349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F03AtanPositive.lo = N3.frac (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f423859236b58c3
  have hBridge10 : q11EdgeS002G007082F03AtanPositive.hi = N3.frac (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_046151569dbc04f8
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1698535942561 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4561721481227344608853051116074059962851201891577163612843901911149095060564474923602631944566499679495812998365654864771733120509382796554230892127340711185150377984 rfl
  have hInt13 : (9697759429264762532366158293395550968000773815521736080759265802430497328034063312487754425489975053952111639476637740596788196404522138591533818822175750793510215509 : Int) * 1099511627776 < ((1698535942561 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1715919744173721018940879563213135405115119685938176810836934037347550920468397503108046109562741206258401470936298765957081793083185989678887008672659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS002G007082F03AtanPositive.lo) = N3.frac (1698535942561) 1099511627776 := root129_rdn_cert (1698535942561 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1698535942563 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4561721518364223300846808395184736164014173852396854386472358686918432849439628818526127111277906756182427948457631731689421548379594830556133695969460923726810841087 rfl
  have hInt17 : (9697759429270472013834067669765147114068259886972584050821229509549372075504122744367815760378165897383369464146994552999279547297088202423464097524591986753484398763 : Int) * 1099511627776 ≤ (1698535942563 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1715919707036842326947122284102459203952147725118486037208477261578213131593243608184550942851334129571786520844321899039393365212973955676984204830539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS002G007082F03AtanPositive.hi) = N3.frac (1698535942563) 1099511627776 := root129_rup_cert (1698535942563 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082F03AtanValue.lo = N3.frac (1698535942561) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082F03AtanValue.hi = N3.frac (1698535942563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698535942561 : Int) * 1099511627776 = (1698535942561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082F03AtanPositive.lo) = q11EdgeS002G007082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698535942563 : Int) * 1099511627776 = (1698535942563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082F03AtanPositive.hi) = q11EdgeS002G007082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082F03 : EV := ⟨⟨((5279708253255 : Rat) / 1099511627776), ((2639854126631 : Rat) / 549755813888)⟩, ⟨((3902003329269 : Rat) / 2199023255552), ((3902003329271 : Rat) / 2199023255552)⟩, ⟨((1698535942561 : Rat) / 1099511627776), ((1698535942563 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082F03AtU_exact : edge q11EdgeS002G007082F03U q11EdgeS002G007082Y = q11EdgeS002G007082F03 := by
  refine q11Edge082_exact q11EdgeS002G007082F03U q11EdgeS002G007082Y q11EdgeS002G007082F03LogArgument q11EdgeS002G007082F03AtanArgument q11EdgeS002G007082F03LogValue q11EdgeS002G007082F03AtanValue q11EdgeS002G007082F03
    q11EdgeS002G007082F03LogArgument_exact q11EdgeS002G007082F03AtanArgument_exact q11EdgeS002G007082F03LogValue_exact q11EdgeS002G007082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F03U = N3.frac (7401916041435663989349) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (7401916041435663989349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7401916041435663989349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082F03LogValue.lo = N3.frac (3902003329269) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082F03LogValue.hi = N3.frac (3902003329271) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902003329269 : Int) * (2199023255552 : Int) = (3902003329269 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) = N3.frac (3902003329269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902003329271 : Int) * (2199023255552 : Int) = (3902003329271 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) = N3.frac (3902003329271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082F03AtanValue.lo = N3.frac (1698535942561) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082F03AtanValue.hi = N3.frac (1698535942563) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902003329269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702980073717 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702980073717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7401916041435663989349 : Int) * (1702980073717 : Int) * (2761196770502753105802438901760000 : Int) = (12605315525891151887094402322840233 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) - (1 : Rat))) = N3.frac (12605315525891151887094402322840233) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1698535942561 : Int) * (4314369953910551727816310784 : Int) = (1021223831662575024080546875 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.lo) = N3.frac (1021223831662575024080546875) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12605315525891151887094402322840233 : Int) * 4314369953910551727816310784 + (1021223831662575024080546875 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (13258898778155199902505952322840233 : Int) * 2761196770502753105802438901760000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.lo)) = N3.frac (13258898778155199902505952322840233) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902003329271 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702980073719 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702980073719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7401916041435663989349 : Int) * (1702980073719 : Int) * (2761196770502753105802438901760000 : Int) = (12605315525905955719177273650818931 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) - (1 : Rat))) = N3.frac (12605315525905955719177273650818931) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1698535942563 : Int) * (4314369953910551727816310784 : Int) = (1021223831663777499466640625 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.hi) = N3.frac (1021223831663777499466640625) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12605315525905955719177273650818931 : Int) * 4314369953910551727816310784 + (1021223831663777499466640625 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (13258898778170773318835923650818931 : Int) * 2761196770502753105802438901760000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.hi)) = N3.frac (13258898778170773318835923650818931) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5279708253255 : Int) * 2761196770502753105802438901760000 ≤ (13258898778155199902505952322840233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2203646758275240884962704184311808 rfl
  have hInt80 : (13258898778155199902505952322840233 : Int) * 1099511627776 < ((5279708253255 : Int)+1) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557550012227512220839734717448191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.lo))) = N3.frac (5279708253255) 1099511627776 := root129_rdn_cert (5279708253255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5279708253262 : Int)-1) * 2761196770502753105802438901760000 < (13258898778170773318835923650818931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2759618474258837011414680606867455 rfl
  have hInt84 : (13258898778170773318835923650818931 : Int) * 1099511627776 ≤ (5279708253262 : Int) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1578296243916094387758294892544 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.hi))) = N3.frac (5279708253262) 1099511627776 := root129_rup_cert (5279708253262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082F03.g.lo = N3.frac (5279708253255) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5279708253255 : Int) * 1099511627776 = (5279708253255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.lo))) = q11EdgeS002G007082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082F03.g.hi = N3.frac (2639854126631) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5279708253262 : Int) * 549755813888 = (2639854126631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F03AtanValue.hi))) = q11EdgeS002G007082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082F03.l.lo = N3.frac (3902003329269) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902003329269 : Int) * 2199023255552 = (3902003329269 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.lo) = q11EdgeS002G007082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082F03.l.hi = N3.frac (3902003329271) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902003329271 : Int) * 2199023255552 = (3902003329271 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F03LogValue.hi) = q11EdgeS002G007082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082F03.a.lo = N3.frac (1698535942561) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698535942561 : Int) * 1099511627776 = (1698535942561 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082F03AtanValue.lo = q11EdgeS002G007082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082F03.a.hi = N3.frac (1698535942563) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698535942563 : Int) * 1099511627776 = (1698535942563 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082F03AtanValue.hi = q11EdgeS002G007082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082F03_exact : edge (q11EdgeS002G007082X + frequencyEdge 3) q11EdgeS002G007082Y = q11EdgeS002G007082F03 := by
  rw [q11EdgeS002G007082F03U_exact]
  exact q11EdgeS002G007082F03AtU_exact

end Li2Lean.P0.Q11Data
end
