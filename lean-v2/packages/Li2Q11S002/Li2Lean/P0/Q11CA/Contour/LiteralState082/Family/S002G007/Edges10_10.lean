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
def q11EdgeS002G007082F01U : Rat := ((4890622208110889979349 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082F01LogArgument : Rat := ((23955201827053966871460683152704021646463801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082F01AtanArgument : Rat := ((4890622208110889979349 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082F01U_exact : q11EdgeS002G007082X + frequencyEdge 1 = q11EdgeS002G007082F01U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 2 + (3 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (4890622208110889979349 : Int) * 1255646916662387005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G007082X + frequencyEdge 1) = N3.frac (4890622208110889979349) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082F01U = N3.frac (4890622208110889979349) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890622208110889979349 : Int) * 1255646916662387005000 = (4890622208110889979349 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X + frequencyEdge 1) = q11EdgeS002G007082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082F01LogArgument_exact : q11EdgeS002G007082F01U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082F01LogArgument := by
  have hBridge1 : q11EdgeS002G007082F01U = N3.frac (4890622208110889979349) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890622208110889979349 : Int) * (4890622208110889979349 : Int) * (1576649179323759456492209704392870025000000 : Int) = (23918185582467437255310058152704021646463801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082F01U * q11EdgeS002G007082F01U) = N3.frac (23918185582467437255310058152704021646463801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01U ^ 2) = (q11EdgeS002G007082F01U * q11EdgeS002G007082F01U) := pow_two q11EdgeS002G007082F01U
  have hBridge8 : (q11EdgeS002G007082F01U ^ 2) = N3.frac (23918185582467437255310058152704021646463801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23918185582467437255310058152704021646463801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (23955201827053966871460683152704021646463801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082F01U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (23955201827053966871460683152704021646463801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082F01LogArgument = N3.frac (23955201827053966871460683152704021646463801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23955201827053966871460683152704021646463801 : Int) * 1576649179323759456492209704392870025000000 = (23955201827053966871460683152704021646463801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082F01U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082F01AtanArgument_exact : q11EdgeS002G007082F01U / q11EdgeS002G007082Y = q11EdgeS002G007082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G007082F01U = N3.frac (4890622208110889979349) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4890622208110889979349 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (4890622208110889979349 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082F01U / q11EdgeS002G007082Y) = N3.frac (4890622208110889979349) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082F01AtanArgument = N3.frac (4890622208110889979349) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4890622208110889979349 : Int) * 192396061775000000000 = (4890622208110889979349 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082F01U / q11EdgeS002G007082Y) = q11EdgeS002G007082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082F01LogK : Int := 4
def q11EdgeS002G007082F01LogDown : Rat := ((522053021131 : Rat) / 549755813888)
def q11EdgeS002G007082F01LogUp : Rat := ((1044106042263 : Rat) / 1099511627776)
def q11EdgeS002G007082F01LogY : Rat := ((-27702792757 : Rat) / 1071808835019)
theorem q11EdgeS002G007082F01LogK_exact : logRed q11EdgeS002G007082F01LogArgument = q11EdgeS002G007082F01LogK := by
  have hBridge1 : q11EdgeS002G007082F01LogArgument = N3.frac (23955201827053966871460683152704021646463801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (767320617598912054624161334765141441976201 : Int) * 23955201827053966871460683152704021646463801 + (-11658471968079524017796121784508660762735874 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082F01LogArgument.num = (23955201827053966871460683152704021646463801 : Int) ∧ q11EdgeS002G007082F01LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (767320617598912054624161334765141441976201) (-11658471968079524017796121784508660762735874) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23955201827053966871460683152704021646463801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23955201827053966871460683152704021646463801 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23955201827053966871460683152704021646463801 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25226386869180151303875355270285920400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23955201827053966871460683152704021646463801 : Int) * 1 * (25226386869180151303875355270285920400000000 : Int) = (23955201827053966871460683152704021646463801 : Int) * 1576649179323759456492209704392870025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082F01LogArgument / pow2z (4 : Int)) = N3.frac (23955201827053966871460683152704021646463801) (25226386869180151303875355270285920400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25226386869180151303875355270285920400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25226386869180151303875355270285920399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23955201827053966871460683152704021646463801 : Int) * 3 ≤ (4 : Int) * 25226386869180151303875355270285920400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29039941995558704601119371623031616660608597 rfl
  have hBridge42 : (q11EdgeS002G007082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25226386869180151303875355270285920400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25226386869180151303875355270285920399999999 rfl
  have hInt45 : (2 : Int) * 25226386869180151303875355270285920400000000 ≤ (23955201827053966871460683152704021646463801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21412831742801598006631338917540224139391403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G007082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23955201827053966871460683152704021646463801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G007082F01LogDown_exact : rdn (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK) = q11EdgeS002G007082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogArgument = N3.frac (23955201827053966871460683152704021646463801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25226386869180151303875355270285920400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23955201827053966871460683152704021646463801 : Int) * 1 * (25226386869180151303875355270285920400000000 : Int) = (23955201827053966871460683152704021646463801 : Int) * 1576649179323759456492209704392870025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK) = N3.frac (23955201827053966871460683152704021646463801) (25226386869180151303875355270285920400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25226386869180151303875355270285920400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044106042262 : Int) * 25226386869180151303875355270285920400000000 ≤ (23955201827053966871460683152704021646463801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16943426862077797797162778458985486970136576 rfl
  have hInt18 : (23955201827053966871460683152704021646463801 : Int) * 1099511627776 < ((1044106042262 : Int)+1) * 25226386869180151303875355270285920400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8282960007102353506712576811300433429863423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK)) = N3.frac (1044106042262) 1099511627776 := root129_rdn_cert (1044106042262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F01LogDown = N3.frac (522053021131) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044106042262 : Int) * 549755813888 = (522053021131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK)) = q11EdgeS002G007082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F01LogUp_exact : rup (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK) = q11EdgeS002G007082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogArgument = N3.frac (23955201827053966871460683152704021646463801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25226386869180151303875355270285920400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23955201827053966871460683152704021646463801 : Int) * 1 * (25226386869180151303875355270285920400000000 : Int) = (23955201827053966871460683152704021646463801 : Int) * 1576649179323759456492209704392870025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK) = N3.frac (23955201827053966871460683152704021646463801) (25226386869180151303875355270285920400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25226386869180151303875355270285920400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044106042263 : Int)-1) * 25226386869180151303875355270285920400000000 < (23955201827053966871460683152704021646463801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16943426862077797797162778458985486970136575 rfl
  have hInt18 : (23955201827053966871460683152704021646463801 : Int) * 1099511627776 ≤ (1044106042263 : Int) * 25226386869180151303875355270285920400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8282960007102353506712576811300433429863424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK)) = N3.frac (1044106042263) 1099511627776 := root129_rup_cert (1044106042263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F01LogUp = N3.frac (1044106042263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044106042263 : Int) * 1099511627776 = (1044106042263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082F01LogArgument / pow2z q11EdgeS002G007082F01LogK)) = q11EdgeS002G007082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F01LogY_exact : logCoordinate q11EdgeS002G007082F01LogDown = q11EdgeS002G007082F01LogY := by
  have hBridge1 : q11EdgeS002G007082F01LogDown = N3.frac (522053021131) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522053021131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27702792757 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082F01LogDown - (1 : Rat)) = N3.frac (-27702792757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522053021131 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1071808835019 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082F01LogDown + (1 : Rat)) = N3.frac (1071808835019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27702792757 : Int) * 549755813888 * (1071808835019 : Int) = (-27702792757 : Int) * 549755813888 * (1071808835019 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082F01LogDown - (1 : Rat)) / (q11EdgeS002G007082F01LogDown + (1 : Rat))) = N3.frac (-27702792757) (1071808835019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082F01LogDown = ((q11EdgeS002G007082F01LogDown - (1 : Rat)) / (q11EdgeS002G007082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082F01LogDown = N3.frac (-27702792757) (1071808835019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt23 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27702792757 : Int) * 1071808835019 = (-27702792757 : Int) * 1071808835019 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082F01LogDown = q11EdgeS002G007082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082F01LogH0 : Rat := ((85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628 : Rat) / 85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265)
def q11EdgeS002G007082F01LogH1 : Rat := ((24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987 : Rat) / 74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865)
def q11EdgeS002G007082F01LogH2 : Rat := ((12976557861973802531529245542011804089288940514493938905260700272631734368 : Rat) / 64851827071866591085903251969549792616482275713737415767251876757507090465)
def q11EdgeS002G007082F01LogH3 : Rat := ((1613783347870437426354150355736596912555059956495 : Rat) / 11290613641440135676247876488976709557214903739413)
def q11EdgeS002G007082F01LogH4 : Rat := ((156091641600141743123252 : Rat) / 1404057329674738396448219)
def q11EdgeS002G007082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F01LogP1 : Rat := ((767444726537291661049 : Rat) / 1148774178824785960730361)
def q11EdgeS002G007082F01LogP2 : Rat := ((588971408289898379480351684180793503780401 : Rat) / 1319682113934561312808193355854420597596547190321)
def q11EdgeS002G007082F01LogP3 : Rat := ((452003001373324616678590789488179098823513008084166314221300649 : Rat) / 1516016736744933298112024072015449697528157094606848680273420495630035881)
def q11EdgeS002G007082F01LogP4 : Rat := ((346887319782986177562963149959600543376193899403878027766996264099761870678431720801 : Rat) / 1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041)
def q11EdgeS002G007082F01LogP5 : Rat := ((266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249 : Rat) / 2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801)
def q11EdgeS002G007082F01LogP6 : Rat := ((204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201 : Rat) / 2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161)
theorem q11EdgeS002G007082F01LogH6_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 6 0 = q11EdgeS002G007082F01LogH6 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082F01LogH5_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 5 1 = q11EdgeS002G007082F01LogH5 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (767444726537291661049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1148774178824785960730361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH6)) = q11EdgeS002G007082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 5 0 q11EdgeS002G007082F01LogH6 q11EdgeS002G007082F01LogH5 q11EdgeS002G007082F01LogH6_exact hBridge32
theorem q11EdgeS002G007082F01LogH4_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 4 2 = q11EdgeS002G007082F01LogH4 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH4 = N3.frac (156091641600141743123252) (1404057329674738396448219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12636515967072645568033971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (767444726537291661049 : Int) * (1 : Int) * (12636515967072645568033971 : Int) = (767444726537291661049 : Int) * 1148774178824785960730361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH5) = N3.frac (767444726537291661049) (12636515967072645568033971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12636515967072645568033971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1404057329674738396448219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12636515967072645568033971 + (767444726537291661049 : Int) * 9) * (1404057329674738396448219 : Int) = (156091641600141743123252 : Int) * 9 * 12636515967072645568033971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH5)) = N3.frac (156091641600141743123252) (1404057329674738396448219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1404057329674738396448219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1404057329674738396448219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156091641600141743123252 : Int) * 1404057329674738396448219 = (156091641600141743123252 : Int) * 1404057329674738396448219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH5)) = q11EdgeS002G007082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 4 1 q11EdgeS002G007082F01LogH5 q11EdgeS002G007082F01LogH4 q11EdgeS002G007082F01LogH5_exact hBridge32
theorem q11EdgeS002G007082F01LogH3_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 3 3 = q11EdgeS002G007082F01LogH3 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH3 = N3.frac (1613783347870437426354150355736596912555059956495) (11290613641440135676247876488976709557214903739413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F01LogH4 = N3.frac (156091641600141743123252) (1404057329674738396448219) := rfl
  have hInt19 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1404057329674738396448219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612944805920019382321125212710958508173557677059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (767444726537291661049 : Int) * (156091641600141743123252 : Int) * (1612944805920019382321125212710958508173557677059 : Int) = (119791707202577719003591860805486340214611348 : Int) * 1148774178824785960730361 * 1404057329674738396448219 := rfl
  have hBridge23 : ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH4) = N3.frac (119791707202577719003591860805486340214611348) (1612944805920019382321125212710958508173557677059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612944805920019382321125212710958508173557677059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11290613641440135676247876488976709557214903739413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1612944805920019382321125212710958508173557677059 + (119791707202577719003591860805486340214611348 : Int) * 7) * (11290613641440135676247876488976709557214903739413 : Int) = (1613783347870437426354150355736596912555059956495 : Int) * 7 * 1612944805920019382321125212710958508173557677059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH4)) = N3.frac (1613783347870437426354150355736596912555059956495) (11290613641440135676247876488976709557214903739413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11290613641440135676247876488976709557214903739413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11290613641440135676247876488976709557214903739413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1613783347870437426354150355736596912555059956495 : Int) * 11290613641440135676247876488976709557214903739413 = (1613783347870437426354150355736596912555059956495 : Int) * 11290613641440135676247876488976709557214903739413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH4)) = q11EdgeS002G007082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 3 2 q11EdgeS002G007082F01LogH4 q11EdgeS002G007082F01LogH3 q11EdgeS002G007082F01LogH4_exact hBridge32
theorem q11EdgeS002G007082F01LogH2_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 2 4 = q11EdgeS002G007082F01LogH2 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH2 = N3.frac (12976557861973802531529245542011804089288940514493938905260700272631734368) (64851827071866591085903251969549792616482275713737415767251876757507090465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F01LogH3 = N3.frac (1613783347870437426354150355736596912555059956495) (11290613641440135676247876488976709557214903739413) := rfl
  have hInt19 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11290613641440135676247876488976709557214903739413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12970365414373318217180650393909958523296455142747483153450375351501418093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (767444726537291661049 : Int) * (1613783347870437426354150355736596912555059956495 : Int) * (12970365414373318217180650393909958523296455142747483153450375351501418093 : Int) = (1238489520096862869719029620369113198497074349291150362064984226063255 : Int) * 1148774178824785960730361 * 11290613641440135676247876488976709557214903739413 := rfl
  have hBridge23 : ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH3) = N3.frac (1238489520096862869719029620369113198497074349291150362064984226063255) (12970365414373318217180650393909958523296455142747483153450375351501418093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12970365414373318217180650393909958523296455142747483153450375351501418093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64851827071866591085903251969549792616482275713737415767251876757507090465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12970365414373318217180650393909958523296455142747483153450375351501418093 + (1238489520096862869719029620369113198497074349291150362064984226063255 : Int) * 5) * (64851827071866591085903251969549792616482275713737415767251876757507090465 : Int) = (12976557861973802531529245542011804089288940514493938905260700272631734368 : Int) * 5 * 12970365414373318217180650393909958523296455142747483153450375351501418093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH3)) = N3.frac (12976557861973802531529245542011804089288940514493938905260700272631734368) (64851827071866591085903251969549792616482275713737415767251876757507090465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64851827071866591085903251969549792616482275713737415767251876757507090465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64851827071866591085903251969549792616482275713737415767251876757507090465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12976557861973802531529245542011804089288940514493938905260700272631734368 : Int) * 64851827071866591085903251969549792616482275713737415767251876757507090465 = (12976557861973802531529245542011804089288940514493938905260700272631734368 : Int) * 64851827071866591085903251969549792616482275713737415767251876757507090465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH3)) = q11EdgeS002G007082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 2 3 q11EdgeS002G007082F01LogH3 q11EdgeS002G007082F01LogH2 q11EdgeS002G007082F01LogH3_exact hBridge32
theorem q11EdgeS002G007082F01LogH1_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 1 5 = q11EdgeS002G007082F01LogH1 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH1 = N3.frac (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987) (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F01LogH2 = N3.frac (12976557861973802531529245542011804089288940514493938905260700272631734368) (64851827071866591085903251969549792616482275713737415767251876757507090465) := rfl
  have hInt19 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64851827071866591085903251969549792616482275713737415767251876757507090465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (767444726537291661049 : Int) * (12976557861973802531529245542011804089288940514493938905260700272631734368 : Int) * (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) = (9958790899777827031345932641864040009459331020275325530146339173348232974817774881252460232032 : Int) * 1148774178824785960730361 * 64851827071866591085903251969549792616482275713737415767251876757507090465 := rfl
  have hBridge23 : ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH2) = N3.frac (9958790899777827031345932641864040009459331020275325530146339173348232974817774881252460232032) (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 + (9958790899777827031345932641864040009459331020275325530146339173348232974817774881252460232032 : Int) * 3) * (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) = (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987 : Int) * 3 * 74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH2)) = N3.frac (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987) (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987 : Int) * 74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 = (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987 : Int) * 74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH2)) = q11EdgeS002G007082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 1 4 q11EdgeS002G007082F01LogH2 q11EdgeS002G007082F01LogH1 q11EdgeS002G007082F01LogH2_exact hBridge32
theorem q11EdgeS002G007082F01LogH0_exact : hsum (q11EdgeS002G007082F01LogY ^ 2) 0 6 = q11EdgeS002G007082F01LogH0 := by
  have hBridge1 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt2 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge6 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge8 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F01LogH0 = N3.frac (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628) (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F01LogH1 = N3.frac (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987) (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865) := rfl
  have hInt19 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (767444726537291661049 : Int) * (24843326920823300026017798019840582546005558336799163588388554694218502109151495623705088293267987 : Int) * (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) = (19065880235027773570155511250060686050617147766584973715885523525159698016165236926599267577676019076589723179726538363 : Int) * 1148774178824785960730361 * 74500104389770566596959356261596155517988297017336664788575225065135461628530033546471507499107865 := rfl
  have hBridge23 : ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH1) = N3.frac (19065880235027773570155511250060686050617147766584973715885523525159698016165236926599267577676019076589723179726538363) (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 + (19065880235027773570155511250060686050617147766584973715885523525159698016165236926599267577676019076589723179726538363 : Int) * 1) * (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) = (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628 : Int) * 1 * 85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH1)) = N3.frac (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628) (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628 : Int) * 85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 = (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628 : Int) * 85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F01LogY ^ 2) * q11EdgeS002G007082F01LogH1)) = q11EdgeS002G007082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 0 5 q11EdgeS002G007082F01LogH1 q11EdgeS002G007082F01LogH0 q11EdgeS002G007082F01LogH1_exact hBridge32
theorem q11EdgeS002G007082F01LogP0_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F01LogP0 := by
  have hBridge1 : q11EdgeS002G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082F01LogP1_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F01LogP1 := by
  have hBridge1 : q11EdgeS002G007082F01LogP1 = N3.frac (767444726537291661049) (1148774178824785960730361) := rfl
  have hBridge2 : q11EdgeS002G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt4 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge8 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge10 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (767444726537291661049 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1 * 1148774178824785960730361 := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogP0 * (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (767444726537291661049 : Int) * 1148774178824785960730361 = (767444726537291661049 : Int) * 1148774178824785960730361 := rfl
  have hBridge19 : (q11EdgeS002G007082F01LogP0 * (q11EdgeS002G007082F01LogY ^ 2)) = q11EdgeS002G007082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 0 q11EdgeS002G007082F01LogP0 q11EdgeS002G007082F01LogP1 q11EdgeS002G007082F01LogP0_exact hBridge19
theorem q11EdgeS002G007082F01LogP2_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F01LogP2 := by
  have hBridge1 : q11EdgeS002G007082F01LogP2 = N3.frac (588971408289898379480351684180793503780401) (1319682113934561312808193355854420597596547190321) := rfl
  have hBridge2 : q11EdgeS002G007082F01LogP1 = N3.frac (767444726537291661049) (1148774178824785960730361) := rfl
  have hBridge3 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt4 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge8 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge10 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge9.trans hBridge8
  have hInt11 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319682113934561312808193355854420597596547190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (767444726537291661049 : Int) * (767444726537291661049 : Int) * (1319682113934561312808193355854420597596547190321 : Int) = (588971408289898379480351684180793503780401 : Int) * 1148774178824785960730361 * 1148774178824785960730361 := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogP1 * (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (588971408289898379480351684180793503780401) (1319682113934561312808193355854420597596547190321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319682113934561312808193355854420597596547190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319682113934561312808193355854420597596547190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588971408289898379480351684180793503780401 : Int) * 1319682113934561312808193355854420597596547190321 = (588971408289898379480351684180793503780401 : Int) * 1319682113934561312808193355854420597596547190321 := rfl
  have hBridge19 : (q11EdgeS002G007082F01LogP1 * (q11EdgeS002G007082F01LogY ^ 2)) = q11EdgeS002G007082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 1 q11EdgeS002G007082F01LogP1 q11EdgeS002G007082F01LogP2 q11EdgeS002G007082F01LogP1_exact hBridge19
theorem q11EdgeS002G007082F01LogP3_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F01LogP3 := by
  have hBridge1 : q11EdgeS002G007082F01LogP3 = N3.frac (452003001373324616678590789488179098823513008084166314221300649) (1516016736744933298112024072015449697528157094606848680273420495630035881) := rfl
  have hBridge2 : q11EdgeS002G007082F01LogP2 = N3.frac (588971408289898379480351684180793503780401) (1319682113934561312808193355854420597596547190321) := rfl
  have hBridge3 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt4 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge8 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge10 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge9.trans hBridge8
  have hInt11 : (1319682113934561312808193355854420597596547190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1516016736744933298112024072015449697528157094606848680273420495630035881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588971408289898379480351684180793503780401 : Int) * (767444726537291661049 : Int) * (1516016736744933298112024072015449697528157094606848680273420495630035881 : Int) = (452003001373324616678590789488179098823513008084166314221300649 : Int) * 1319682113934561312808193355854420597596547190321 * 1148774178824785960730361 := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogP2 * (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (452003001373324616678590789488179098823513008084166314221300649) (1516016736744933298112024072015449697528157094606848680273420495630035881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1516016736744933298112024072015449697528157094606848680273420495630035881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1516016736744933298112024072015449697528157094606848680273420495630035881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (452003001373324616678590789488179098823513008084166314221300649 : Int) * 1516016736744933298112024072015449697528157094606848680273420495630035881 = (452003001373324616678590789488179098823513008084166314221300649 : Int) * 1516016736744933298112024072015449697528157094606848680273420495630035881 := rfl
  have hBridge19 : (q11EdgeS002G007082F01LogP2 * (q11EdgeS002G007082F01LogY ^ 2)) = q11EdgeS002G007082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 2 q11EdgeS002G007082F01LogP2 q11EdgeS002G007082F01LogP3 q11EdgeS002G007082F01LogP2_exact hBridge19
theorem q11EdgeS002G007082F01LogP4_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F01LogP4 := by
  have hBridge1 : q11EdgeS002G007082F01LogP4 = N3.frac (346887319782986177562963149959600543376193899403878027766996264099761870678431720801) (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041) := rfl
  have hBridge2 : q11EdgeS002G007082F01LogP3 = N3.frac (452003001373324616678590789488179098823513008084166314221300649) (1516016736744933298112024072015449697528157094606848680273420495630035881) := rfl
  have hBridge3 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt4 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge8 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge10 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge9.trans hBridge8
  have hInt11 : (1516016736744933298112024072015449697528157094606848680273420495630035881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (452003001373324616678590789488179098823513008084166314221300649 : Int) * (767444726537291661049 : Int) * (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 : Int) = (346887319782986177562963149959600543376193899403878027766996264099761870678431720801 : Int) * 1516016736744933298112024072015449697528157094606848680273420495630035881 * 1148774178824785960730361 := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogP3 * (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (346887319782986177562963149959600543376193899403878027766996264099761870678431720801) (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346887319782986177562963149959600543376193899403878027766996264099761870678431720801 : Int) * 1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 = (346887319782986177562963149959600543376193899403878027766996264099761870678431720801 : Int) * 1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 := rfl
  have hBridge19 : (q11EdgeS002G007082F01LogP3 * (q11EdgeS002G007082F01LogY ^ 2)) = q11EdgeS002G007082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 3 q11EdgeS002G007082F01LogP3 q11EdgeS002G007082F01LogP4 q11EdgeS002G007082F01LogP3_exact hBridge19
theorem q11EdgeS002G007082F01LogP5_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F01LogP5 := by
  have hBridge1 : q11EdgeS002G007082F01LogP5 = N3.frac (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249) (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801) := rfl
  have hBridge2 : q11EdgeS002G007082F01LogP4 = N3.frac (346887319782986177562963149959600543376193899403878027766996264099761870678431720801) (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041) := rfl
  have hBridge3 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt4 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge8 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge10 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge9.trans hBridge8
  have hInt11 : (1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346887319782986177562963149959600543376193899403878027766996264099761870678431720801 : Int) * (767444726537291661049 : Int) * (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 : Int) = (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249 : Int) * 1741560881838792465902945990530819219901025125080597358693966300223945856251351433553879396083041 * 1148774178824785960730361 := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogP4 * (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249) (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249 : Int) * 2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 = (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249 : Int) * 2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 := rfl
  have hBridge19 : (q11EdgeS002G007082F01LogP4 * (q11EdgeS002G007082F01LogY ^ 2)) = q11EdgeS002G007082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 4 q11EdgeS002G007082F01LogP4 q11EdgeS002G007082F01LogP5 q11EdgeS002G007082F01LogP4_exact hBridge19
theorem q11EdgeS002G007082F01LogP6_exact : (q11EdgeS002G007082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F01LogP6 := by
  have hBridge1 : q11EdgeS002G007082F01LogP6 = N3.frac (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201) (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161) := rfl
  have hBridge2 : q11EdgeS002G007082F01LogP5 = N3.frac (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249) (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801) := rfl
  have hBridge3 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hInt4 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge8 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge10 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge9.trans hBridge8
  have hInt11 : (2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266216844270107870744631883921054275704965295245998931051272876196188952587595008222002053333500694780249 : Int) * (767444726537291661049 : Int) * (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 : Int) = (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201 : Int) * 2000660171907728908628072964501628512825855555884408183522485471342322125562591723504133634885137758299714120506965907801 * 1148774178824785960730361 := rfl
  have hBridge15 : (q11EdgeS002G007082F01LogP5 * (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201) (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201 : Int) * 2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 = (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201 : Int) * 2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 := rfl
  have hBridge19 : (q11EdgeS002G007082F01LogP5 * (q11EdgeS002G007082F01LogY ^ 2)) = q11EdgeS002G007082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01LogY ^ 2) 5 q11EdgeS002G007082F01LogP5 q11EdgeS002G007082F01LogP6 q11EdgeS002G007082F01LogP5_exact hBridge19
def q11EdgeS002G007082F01LogPositive : QI := ⟨((1495821618211 : Rat) / 549755813888), ((373955404553 : Rat) / 137438953472)⟩
theorem q11EdgeS002G007082F01LogPositive_exact : logPos q11EdgeS002G007082F01LogArgument q11EdgeS002G007082F01LogK = q11EdgeS002G007082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082F01LogArgument q11EdgeS002G007082F01LogK q11EdgeS002G007082F01LogDown q11EdgeS002G007082F01LogUp q11EdgeS002G007082F01LogY q11EdgeS002G007082F01LogH0 q11EdgeS002G007082F01LogP6 q11EdgeS002G007082F01LogPositive
    q11EdgeS002G007082F01LogDown_exact q11EdgeS002G007082F01LogUp_exact q11EdgeS002G007082F01LogY_exact q11EdgeS002G007082F01LogH0_exact q11EdgeS002G007082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01LogDown = N3.frac (522053021131) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082F01LogUp = N3.frac (1044106042263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082F01LogY = N3.frac (-27702792757) (1071808835019) := rfl
  have hBridge7 : q11EdgeS002G007082F01LogH0 = N3.frac (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628) (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265) := rfl
  have hBridge8 : q11EdgeS002G007082F01LogP6 = N3.frac (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201) (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522053021131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522053021130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1071808835019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071808835018 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27702792757 : Int) * 1 < (0 : Int) * 1071808835019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27702792756 rfl
  have hBridge16 : q11EdgeS002G007082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082F01LogY) = N3.frac (27702792757) (1071808835019) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27702792757) (1071808835019))
  have hInt18 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27702792757 : Int) * (85602862122954542198215498992708613734712215927266268379955541797613383958193700075714538093219680124119915989311045927628 : Int) * (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) = (-2371438348798254735048975183820348980381496294869292018486650507292934813003308425260535057488446745352326069668134532543987304590396 : Int) * 1071808835019 * 85583796242719514424645343481458553048661598779499683406239656274088224260177534838787938825642004105043326266131319389265 := rfl
  have hBridge22 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0) = N3.frac (-2371438348798254735048975183820348980381496294869292018486650507292934813003308425260535057488446745352326069668134532543987304590396) (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2371438348798254735048975183820348980381496294869292018486650507292934813003308425260535057488446745352326069668134532543987304590396 : Int) * (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) = (-4742876697596509470097950367640697960762992589738584036973301014585869626006616850521070114976893490704652139336269065087974609180792 : Int) * 1 * 91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) = N3.frac (-4742876697596509470097950367640697960762992589738584036973301014585869626006616850521070114976893490704652139336269065087974609180792) (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2463345476043842239708538312621196396750419212858434727411639238785387910644504954025791620070940170677570311025582526650119707613294344052755340672233912059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27702792757 : Int) * (204306713250493695311166648017449161661514954826379161176558473159432980400023937223154541631666122710283099873249549247821201 : Int) * (2463345476043842239708538312621196396750419212858434727411639238785387910644504954025791620070940170677570311025582526650119707613294344052755340672233912059 : Int) = (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * 1071808835019 * 2298306746090756390837937010656639710893914266298663563779976334187960262797174749014496880723757730494747147840204480905548630298507401347446161 := rfl
  have hBridge32 : ((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) = N3.frac (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157) (2463345476043842239708538312621196396750419212858434727411639238785387910644504954025791620070940170677570311025582526650119707613294344052755340672233912059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1071808835019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27702792757 : Int) * (-27702792757 : Int) * (1148774178824785960730361 : Int) = (767444726537291661049 : Int) * 1071808835019 * 1071808835019 := rfl
  have hBridge37 : (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) = N3.frac (767444726537291661049) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082F01LogY ^ 2) = (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogY) := pow_two q11EdgeS002G007082F01LogY
  have hBridge39 : (q11EdgeS002G007082F01LogY ^ 2) = N3.frac (767444726537291661049) (1148774178824785960730361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1148774178824785960730361 - (767444726537291661049 : Int) * 1) * (1148774178824785960730361 : Int) = (1148006734098248669069312 : Int) * 1 * 1148774178824785960730361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2)) = N3.frac (1148006734098248669069312) (1148774178824785960730361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2463345476043842239708538312621196396750419212858434727411639238785387910644504954025791620070940170677570311025582526650119707613294344052755340672233912059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1148774178824785960730361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2461699824940190751532722691552215122152027611994028198412265399439865611337671845882792200912559909076175884080761167453810000188556812478834528944367075328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1148006734098248669069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * 1148774178824785960730361 * (2461699824940190751532722691552215122152027611994028198412265399439865611337671845882792200912559909076175884080761167453810000188556812478834528944367075328 : Int) = (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * 2463345476043842239708538312621196396750419212858434727411639238785387910644504954025791620070940170677570311025582526650119707613294344052755340672233912059 * (1148006734098248669069312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))) = N3.frac (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157) (2461699824940190751532722691552215122152027611994028198412265399439865611337671845882792200912559909076175884080761167453810000188556812478834528944367075328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2461699824940190751532722691552215122152027611994028198412265399439865611337671845882792200912559909076175884080761167453810000188556812478834528944367075328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * (1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 : Int) = (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * 1 * 2461699824940190751532722691552215122152027611994028198412265399439865611337671845882792200912559909076175884080761167453810000188556812478834528944367075328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2)))) = N3.frac (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157) (1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G007082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G007082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1044106042263 : Int) * 549755813888 - (522053021131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G007082F01LogUp - q11EdgeS002G007082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044106042262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522053021131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1044106042262 : Int) = (1 : Int) * 1099511627776 * (522053021131 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082F01LogUp - q11EdgeS002G007082F01LogDown) / q11EdgeS002G007082F01LogDown) = N3.frac (1) (1044106042262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4742876697596509470097950367640697960762992589738584036973301014585869626006616850521070114976893490704652139336269065087974609180792 : Int) * 1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 - (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * 91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035) * (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) = (-24501844745273051145675731302458830403371808059962815581301571463940190603742345126632536909319587513495218915013998498154130408014992187595393153709370593413 : Int) * 91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 * 1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) = N3.frac (-24501844745273051145675731302458830403371808059962815581301571463940190603742345126632536909319587513495218915013998498154130408014992187595393153709370593413) (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24501844745273051145675731302458830403371808059962815581301571463940190603742345126632536909319587513495218915013998498154130408014992187595393153709370593413 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640) * (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 : Int) = (122963407602045455046710505985808801620153791300122750561116717560498361804330666557881624820948986947688676995611981953014959218046718232094678751642450267537387499675609227 : Int) * 473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogK : Rat) * L2.lo)) = N3.frac (122963407602045455046710505985808801620153791300122750561116717560498361804330666557881624820948986947688676995611981953014959218046718232094678751642450267537387499675609227) (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4742876697596509470097950367640697960762992589738584036973301014585869626006616850521070114976893490704652139336269065087974609180792 : Int) * 1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 + (5659866536042252669140352277917759045292338576211398818777699668428118875652706090732228328605375226060703868588165230956055965093841157 : Int) * 91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035) * (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) = (-24501844745273051141317634069706295848133736805966141116426470760257413513283516381942885375067003823631403101987859574087388429202104959759230060587112902523 : Int) * 91729468947412672115856491659105197370019399005017547931321051706649493800727296769676586686699595384578903227822932590677526224671035 * 1230849912470095375766361345776107561076013805997014099206132699719932805668835922941396100456279954538087942040380583726905000094278406239417264472183537664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) = N3.frac (-24501844745273051141317634069706295848133736805966141116426470760257413513283516381942885375067003823631403101987859574087388429202104959759230060587112902523) (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044106042262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24501844745273051141317634069706295848133736805966141116426470760257413513283516381942885375067003823631403101987859574087388429202104959759230060587112902523 : Int) * 1044106042262 + (1 : Int) * 473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640) * (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) = (-24501844744819191861589344183628577730713399854932448090313302405129064413711361366969226965369438836899044210060974404313892749867455005640279661463753895803 : Int) * 473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 * 1044106042262 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogUp - q11EdgeS002G007082F01LogDown) / q11EdgeS002G007082F01LogDown)) = N3.frac (-24501844744819191861589344183628577730713399854932448090313302405129064413711361366969226965369438836899044210060974404313892749867455005640279661463753895803) (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24501844744819191861589344183628577730713399854932448090313302405129064413711361366969226965369438836899044210060974404313892749867455005640279661463753895803 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640) * (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 : Int) = (122963407602088738441140847323397512362278215726919241529348427071306021707171130970306857371062679803325838698688887701747420488273170418764462076112093425803331273640220533 : Int) * 473877216300986719670049118123801411014265315308850428194361089392174130182501830332437498675667782497163857685546524734858425036297186402175646821790662000640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogUp - q11EdgeS002G007082F01LogDown) / q11EdgeS002G007082F01LogDown)) + ((q11EdgeS002G007082F01LogK : Rat) * L2.hi)) = N3.frac (122963407602088738441140847323397512362278215726919241529348427071306021707171130970306857371062679803325838698688887701747420488273170418764462076112093425803331273640220533) (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991643236422 : Int) * 45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 ≤ (122963407602045455046710505985808801620153791300122750561116717560498361804330666557881624820948986947688676995611981953014959218046718232094678751642450267537387499675609227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1952209663260890045425943022368816660791508278118919599550966075268549232625939022178034187229309822091193155390951315507560276086298566696877215222212706803773143255089152 rfl
  have hInt115 : (122963407602045455046710505985808801620153791300122750561116717560498361804330666557881624820948986947688676995611981953014959218046718232094678751642450267537387499675609227 : Int) * 1099511627776 < ((2991643236422 : Int)+1) * 45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43240243368373127867443426305538880159874358126304834920327525268437021959400373837589641086252801393229761900374822909237086276600124391884632071829051293196226856744910847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogK : Rat) * L2.lo))) = N3.frac (2991643236422) 1099511627776 := root129_rdn_cert (2991643236422 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991643236424 : Int)-1) * 45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 < (122963407602088738441140847323397512362278215726919241529348427071306021707171130970306857371062679803325838698688887701747420488273170418764462076112093425803331273640220533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4350352097402128468021056568903993674231179439024393646983278953088010186066467233256284481864640393387265601785717048325961622127947288953488771020377123526159222448324607 rfl
  have hInt119 : (122963407602088738441140847323397512362278215726919241529348427071306021707171130970306857371062679803325838698688887701747420488273170418764462076112093425803331273640220533 : Int) * 1099511627776 ≤ (2991643236424 : Int) * 45192453031634017912869369327907696820665866404423754519878491343705571192026312859767675273482111215320955055765774224744646552686422958581509287051264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40842100934231889444848312759003703146434686965399360872895212390617561005959845626511390791617470821933689453980057176418684930558475669628020516030886876473840777551675392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogUp - q11EdgeS002G007082F01LogDown) / q11EdgeS002G007082F01LogDown)) + ((q11EdgeS002G007082F01LogK : Rat) * L2.hi))) = N3.frac (2991643236424) 1099511627776 := root129_rup_cert (2991643236424 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082F01LogPositive.lo = N3.frac (1495821618211) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G007082F01LogPositive.hi = N3.frac (373955404553) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991643236422 : Int) * 549755813888 = (1495821618211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogK : Rat) * L2.lo))) = q11EdgeS002G007082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991643236424 : Int) * 137438953472 = (373955404553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082F01LogY * q11EdgeS002G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F01LogY) * q11EdgeS002G007082F01LogP6) / ((1 : Rat) - (q11EdgeS002G007082F01LogY ^ 2))))) + ((q11EdgeS002G007082F01LogUp - q11EdgeS002G007082F01LogDown) / q11EdgeS002G007082F01LogDown)) + ((q11EdgeS002G007082F01LogK : Rat) * L2.hi))) = q11EdgeS002G007082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082F01LogValue : QI := ⟨((1495821618211 : Rat) / 549755813888), ((373955404553 : Rat) / 137438953472)⟩
theorem q11EdgeS002G007082F01LogValue_exact : logI q11EdgeS002G007082F01LogArgument = q11EdgeS002G007082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082F01LogArgument q11EdgeS002G007082F01LogK q11EdgeS002G007082F01LogPositive q11EdgeS002G007082F01LogValue q11EdgeS002G007082F01LogK_exact q11EdgeS002G007082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01LogArgument = N3.frac (23955201827053966871460683152704021646463801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (23955201827053966871460683152704021646463801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23955201827053966871460683152704021646463800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F01LogPositive.lo = N3.frac (1495821618211) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G007082F01LogPositive.hi = N3.frac (373955404553) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G007082F01LogValue.lo = N3.frac (1495821618211) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G007082F01LogValue.hi = N3.frac (373955404553) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1495821618211 : Int) * 549755813888 = (1495821618211 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G007082F01LogPositive.lo = q11EdgeS002G007082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373955404553 : Int) * 137438953472 = (373955404553 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G007082F01LogPositive.hi = q11EdgeS002G007082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082F01AtanMagnitude : Rat := ((4890622208110889979349 : Rat) / 192396061775000000000)
def q11EdgeS002G007082F01AtanReduced : Rat := ((192396061775000000000 : Rat) / 4890622208110889979349)
def q11EdgeS002G007082F01AtanRatio : Rat := ((192396061775000000000 : Rat) / 4890622208110889979349)
def q11EdgeS002G007082F01AtanDown : Rat := ((43254559043 : Rat) / 1099511627776)
def q11EdgeS002G007082F01AtanUp : Rat := ((10813639761 : Rat) / 274877906944)
def q11EdgeS002G007082F01AtanIndex : Nat := 0
theorem q11EdgeS002G007082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082F01AtanArgument = q11EdgeS002G007082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082F01AtanArgument = N3.frac (4890622208110889979349) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (4890622208110889979349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890622208110889979349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082F01AtanMagnitude = N3.frac (4890622208110889979349) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4890622208110889979349 : Int) * 192396061775000000000 = (4890622208110889979349 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082F01AtanArgument = q11EdgeS002G007082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082F01AtanMagnitude = q11EdgeS002G007082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G007082F01AtanMagnitude = N3.frac (4890622208110889979349) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (4890622208110889979349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4698226146335889979348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (4890622208110889979349 : Int) = (192396061775000000000 : Int) * 1 * (4890622208110889979349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082F01AtanMagnitude) = N3.frac (192396061775000000000) (4890622208110889979349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082F01AtanReduced = N3.frac (192396061775000000000) (4890622208110889979349) := rfl
  have hInt14 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 4890622208110889979349 = (192396061775000000000 : Int) * 4890622208110889979349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082F01AtanMagnitude) = q11EdgeS002G007082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082F01AtanIndex_exact : atIdx q11EdgeS002G007082F01AtanReduced = q11EdgeS002G007082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G007082F01AtanReduced = N3.frac (192396061775000000000) (4890622208110889979349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4890622208110889979349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890622208110889979348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 4890622208110889979349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3351453713910889979348 rfl
  have hBridge13 : q11EdgeS002G007082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082F01AtanIndex]
theorem q11EdgeS002G007082F01AtanRatio_exact : (q11EdgeS002G007082F01AtanReduced - (q11EdgeS002G007082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082F01AtanReduced * ((q11EdgeS002G007082F01AtanIndex : Rat) / 4)) = q11EdgeS002G007082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G007082F01AtanReduced = N3.frac (192396061775000000000) (4890622208110889979349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 4890622208110889979349) * (4890622208110889979349 : Int) = (192396061775000000000 : Int) * 4890622208110889979349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082F01AtanReduced - ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (4890622208110889979349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4890622208110889979349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082F01AtanReduced * ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082F01AtanReduced * ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (4890622208110889979349 : Int) = (192396061775000000000 : Int) * 4890622208110889979349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F01AtanReduced - ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F01AtanReduced * ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (4890622208110889979349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082F01AtanRatio = N3.frac (192396061775000000000) (4890622208110889979349) := rfl
  have hInt35 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4890622208110889979349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 4890622208110889979349 = (192396061775000000000 : Int) * 4890622208110889979349 := rfl
  have hBridge38 : ((q11EdgeS002G007082F01AtanReduced - ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F01AtanReduced * ((q11EdgeS002G007082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082F01AtanDown_exact : rdn q11EdgeS002G007082F01AtanRatio = q11EdgeS002G007082F01AtanDown := by
  have hBridge1 : q11EdgeS002G007082F01AtanRatio = N3.frac (192396061775000000000) (4890622208110889979349) := rfl
  have hInt2 : 0 < (4890622208110889979349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43254559043 : Int) * 4890622208110889979349 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2182577759371628796993 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((43254559043 : Int)+1) * 4890622208110889979349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2708044448739261182355 rfl
  have hBridge5 : (rdn q11EdgeS002G007082F01AtanRatio) = N3.frac (43254559043) 1099511627776 := root129_rdn_cert (43254559043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43254559043 : Int) * 1099511627776 = (43254559043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082F01AtanRatio) = q11EdgeS002G007082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082F01AtanUp_exact : rup q11EdgeS002G007082F01AtanRatio = q11EdgeS002G007082F01AtanUp := by
  have hBridge1 : q11EdgeS002G007082F01AtanRatio = N3.frac (192396061775000000000) (4890622208110889979349) := rfl
  have hInt2 : 0 < (4890622208110889979349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43254559044 : Int)-1) * 4890622208110889979349 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182577759371628796992 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (43254559044 : Int) * 4890622208110889979349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708044448739261182356 rfl
  have hBridge5 : (rup q11EdgeS002G007082F01AtanRatio) = N3.frac (43254559044) 1099511627776 := root129_rup_cert (43254559044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F01AtanUp = N3.frac (10813639761) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43254559044 : Int) * 274877906944 = (10813639761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082F01AtanRatio) = q11EdgeS002G007082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082F01AtanH0 : Rat := ((8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G007082F01AtanH1 : Rat := ((2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G007082F01AtanH2 : Rat := ((1223073111841604711376905158746479994852438755734046388627356757966072121213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G007082F01AtanH3 : Rat := ((144514720324031878104423014078715051506691937971439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G007082F01AtanH4 : Rat := ((13281345403858881564085295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G007082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F01AtanP1 : Rat := ((1870956878004373075849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082F01AtanP2 : Rat := ((3500479639351870556675423602636381107070801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082F01AtanP3 : Rat := ((6549246457559649543148338498060447645991903294867369202986185049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082F01AtanP4 : Rat := ((12253357705517001759535644594112430065537805678785782602040709074327062286518426781601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082F01AtanP5 : Rat := ((22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082F01AtanP6 : Rat := ((42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082F01AtanH6_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 6 0 = q11EdgeS002G007082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082F01AtanH5_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 5 1 = q11EdgeS002G007082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1870956878004373075849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH6)) = q11EdgeS002G007082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F01AtanDown ^ 2) 5 0 q11EdgeS002G007082F01AtanH6 q11EdgeS002G007082F01AtanH5 q11EdgeS002G007082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23e5ce76cc7b62cb : q11EdgeS002G007082F01AtanH4 = N3.frac (13281345403858881564085295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanH4_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 4 2 = q11EdgeS002G007082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH4 = N3.frac (13281345403858881564085295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23e5ce76cc7b62cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1870956878004373075849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1870956878004373075849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH5) = N3.frac (-1870956878004373075849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1870956878004373075849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281345403858881564085295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH5)) = N3.frac (13281345403858881564085295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281345403858881564085295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281345403858881564085295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH5)) = q11EdgeS002G007082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F01AtanDown ^ 2) 4 1 q11EdgeS002G007082F01AtanH5 q11EdgeS002G007082F01AtanH4 q11EdgeS002G007082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40017f932dd09c43 : q11EdgeS002G007082F01AtanH3 = N3.frac (144514720324031878104423014078715051506691937971439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanH3_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 3 3 = q11EdgeS002G007082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH3 = N3.frac (144514720324031878104423014078715051506691937971439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40017f932dd09c43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F01AtanH4 = N3.frac (13281345403858881564085295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23e5ce76cc7b62cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1870956878004373075849 : Int) * (13281345403858881564085295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24848824532501542534540622885281062749340540455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH4) = N3.frac (-24848824532501542534540622885281062749340540455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24848824532501542534540622885281062749340540455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144514720324031878104423014078715051506691937971439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH4)) = N3.frac (144514720324031878104423014078715051506691937971439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144514720324031878104423014078715051506691937971439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144514720324031878104423014078715051506691937971439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH4)) = q11EdgeS002G007082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F01AtanDown ^ 2) 3 2 q11EdgeS002G007082F01AtanH4 q11EdgeS002G007082F01AtanH3 q11EdgeS002G007082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bccf5db9e732d774 : q11EdgeS002G007082F01AtanH2 = N3.frac (1223073111841604711376905158746479994852438755734046388627356757966072121213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanH2_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 2 4 = q11EdgeS002G007082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH2 = N3.frac (1223073111841604711376905158746479994852438755734046388627356757966072121213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bccf5db9e732d774
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F01AtanH3 = N3.frac (144514720324031878104423014078715051506691937971439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40017f932dd09c43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1870956878004373075849 : Int) * (144514720324031878104423014078715051506691937971439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-270380809963125804864001853672507323201516960151509870183267905942676711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH3) = N3.frac (-270380809963125804864001853672507323201516960151509870183267905942676711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-270380809963125804864001853672507323201516960151509870183267905942676711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223073111841604711376905158746479994852438755734046388627356757966072121213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH3)) = N3.frac (1223073111841604711376905158746479994852438755734046388627356757966072121213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223073111841604711376905158746479994852438755734046388627356757966072121213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223073111841604711376905158746479994852438755734046388627356757966072121213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH3)) = q11EdgeS002G007082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F01AtanDown ^ 2) 2 3 q11EdgeS002G007082F01AtanH3 q11EdgeS002G007082F01AtanH2 q11EdgeS002G007082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c8979489d369c35 : q11EdgeS002G007082F01AtanH1 = N3.frac (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanH1_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 1 5 = q11EdgeS002G007082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH1 = N3.frac (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c8979489d369c35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F01AtanH2 = N3.frac (1223073111841604711376905158746479994852438755734046388627356757966072121213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bccf5db9e732d774
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1870956878004373075849 : Int) * (1223073111841604711376905158746479994852438755734046388627356757966072121213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2288317050902262172794781354587135564144652627893626873814866273805555887926480421368668770884837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH2) = N3.frac (-2288317050902262172794781354587135564144652627893626873814866273805555887926480421368668770884837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2288317050902262172794781354587135564144652627893626873814866273805555887926480421368668770884837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH2)) = N3.frac (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH2)) = q11EdgeS002G007082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F01AtanDown ^ 2) 1 4 q11EdgeS002G007082F01AtanH2 q11EdgeS002G007082F01AtanH1 q11EdgeS002G007082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9a5b689fe4accc2 : q11EdgeS002G007082F01AtanH0 = N3.frac (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanH0_exact : hsum (-q11EdgeS002G007082F01AtanDown ^ 2) 0 6 = q11EdgeS002G007082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge8 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (-1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F01AtanH0 = N3.frac (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9a5b689fe4accc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F01AtanH1 = N3.frac (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c8979489d369c35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1870956878004373075849 : Int) * (2464776709437748882993455289271245556801979070694040322415018190760858227388713354855152541640860443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4611490937267542440974642312456661888276175819081662267181171425901329043120713214885408874229450086142037567634862741107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH1) = N3.frac (-4611490937267542440974642312456661888276175819081662267181171425901329043120713214885408874229450086142037567634862741107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4611490937267542440974642312456661888276175819081662267181171425901329043120713214885408874229450086142037567634862741107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH1)) = N3.frac (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F01AtanDown ^ 2)) * q11EdgeS002G007082F01AtanH1)) = q11EdgeS002G007082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F01AtanDown ^ 2) 0 5 q11EdgeS002G007082F01AtanH1 q11EdgeS002G007082F01AtanH0 q11EdgeS002G007082F01AtanH1_exact hBridge33
theorem q11EdgeS002G007082F01AtanP0_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_538ea7e59d6f102d : q11EdgeS002G007082F01AtanP1 = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanP1_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP1 = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_538ea7e59d6f102d
  have hBridge2 : q11EdgeS002G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge10 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1870956878004373075849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01AtanP0 * (q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1870956878004373075849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1870956878004373075849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F01AtanP0 * (q11EdgeS002G007082F01AtanDown ^ 2)) = q11EdgeS002G007082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01AtanDown ^ 2) 0 q11EdgeS002G007082F01AtanP0 q11EdgeS002G007082F01AtanP1 q11EdgeS002G007082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0853827b4f01d07e : q11EdgeS002G007082F01AtanP2 = N3.frac (3500479639351870556675423602636381107070801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanP2_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP2 = N3.frac (3500479639351870556675423602636381107070801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0853827b4f01d07e
  have hBridge2 : q11EdgeS002G007082F01AtanP1 = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_538ea7e59d6f102d
  have hBridge3 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge10 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1870956878004373075849 : Int) * (1870956878004373075849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3500479639351870556675423602636381107070801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01AtanP1 * (q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (3500479639351870556675423602636381107070801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3500479639351870556675423602636381107070801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3500479639351870556675423602636381107070801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F01AtanP1 * (q11EdgeS002G007082F01AtanDown ^ 2)) = q11EdgeS002G007082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01AtanDown ^ 2) 1 q11EdgeS002G007082F01AtanP1 q11EdgeS002G007082F01AtanP2 q11EdgeS002G007082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fd4af2dcc7e584c : q11EdgeS002G007082F01AtanP3 = N3.frac (6549246457559649543148338498060447645991903294867369202986185049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanP3_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP3 = N3.frac (6549246457559649543148338498060447645991903294867369202986185049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fd4af2dcc7e584c
  have hBridge2 : q11EdgeS002G007082F01AtanP2 = N3.frac (3500479639351870556675423602636381107070801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0853827b4f01d07e
  have hBridge3 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge10 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3500479639351870556675423602636381107070801 : Int) * (1870956878004373075849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6549246457559649543148338498060447645991903294867369202986185049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01AtanP2 * (q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (6549246457559649543148338498060447645991903294867369202986185049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6549246457559649543148338498060447645991903294867369202986185049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6549246457559649543148338498060447645991903294867369202986185049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F01AtanP2 * (q11EdgeS002G007082F01AtanDown ^ 2)) = q11EdgeS002G007082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01AtanDown ^ 2) 2 q11EdgeS002G007082F01AtanP2 q11EdgeS002G007082F01AtanP3 q11EdgeS002G007082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7b0a931674cee932 : q11EdgeS002G007082F01AtanP4 = N3.frac (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanP4_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP4 = N3.frac (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7b0a931674cee932
  have hBridge2 : q11EdgeS002G007082F01AtanP3 = N3.frac (6549246457559649543148338498060447645991903294867369202986185049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fd4af2dcc7e584c
  have hBridge3 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge10 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6549246457559649543148338498060447645991903294867369202986185049 : Int) * (1870956878004373075849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01AtanP3 * (q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F01AtanP3 * (q11EdgeS002G007082F01AtanDown ^ 2)) = q11EdgeS002G007082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01AtanDown ^ 2) 3 q11EdgeS002G007082F01AtanP3 q11EdgeS002G007082F01AtanP4 q11EdgeS002G007082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4cc609847cbe36c8 : q11EdgeS002G007082F01AtanP5 = N3.frac (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanP5_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP5 = N3.frac (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cc609847cbe36c8
  have hBridge2 : q11EdgeS002G007082F01AtanP4 = N3.frac (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7b0a931674cee932
  have hBridge3 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge10 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12253357705517001759535644594112430065537805678785782602040709074327062286518426781601 : Int) * (1870956878004373075849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01AtanP4 * (q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F01AtanP4 * (q11EdgeS002G007082F01AtanDown ^ 2)) = q11EdgeS002G007082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01AtanDown ^ 2) 4 q11EdgeS002G007082F01AtanP4 q11EdgeS002G007082F01AtanP5 q11EdgeS002G007082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7f798f8cb59b6b4 : q11EdgeS002G007082F01AtanP6 = N3.frac (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanP6_exact : (q11EdgeS002G007082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G007082F01AtanP6 = N3.frac (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7f798f8cb59b6b4
  have hBridge2 : q11EdgeS002G007082F01AtanP5 = N3.frac (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cc609847cbe36c8
  have hBridge3 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43254559043 : Int) * (43254559043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1870956878004373075849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F01AtanDown ^ 2) = (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanDown) := pow_two q11EdgeS002G007082F01AtanDown
  have hBridge10 : (q11EdgeS002G007082F01AtanDown ^ 2) = N3.frac (1870956878004373075849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22925503877784917850592470793971685169241108779262023513111154636150779009463832082788087252130094130654249 : Int) * (1870956878004373075849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F01AtanP5 * (q11EdgeS002G007082F01AtanDown ^ 2)) = N3.frac (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F01AtanP5 * (q11EdgeS002G007082F01AtanDown ^ 2)) = q11EdgeS002G007082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F01AtanDown ^ 2) 5 q11EdgeS002G007082F01AtanP5 q11EdgeS002G007082F01AtanP6 q11EdgeS002G007082F01AtanP5_exact hBridge19
def q11EdgeS002G007082F01AtanSeries : QI := ⟨((6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Rat) / (45045 * 2 ^ 520)), ((6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G007082F01AtanShifted : QI := ⟨((6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Rat) / (45045 * 2 ^ 520)), ((6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G007082F01AtanPositive : QI := ⟨((4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G007082F01AtanValue : QI := ⟨((420969140075 : Rat) / 274877906944), ((841938280151 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7eac2744c14afdb7 : q11EdgeS002G007082F01AtanSeries.lo = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ede6729824e85074 : q11EdgeS002G007082F01AtanSeries.hi = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanSeries_exact : atser q11EdgeS002G007082F01AtanRatio = q11EdgeS002G007082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082F01AtanRatio q11EdgeS002G007082F01AtanDown q11EdgeS002G007082F01AtanUp q11EdgeS002G007082F01AtanH0 q11EdgeS002G007082F01AtanP6 q11EdgeS002G007082F01AtanSeries
    q11EdgeS002G007082F01AtanDown_exact q11EdgeS002G007082F01AtanUp_exact q11EdgeS002G007082F01AtanH0_exact q11EdgeS002G007082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01AtanDown = N3.frac (43254559043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082F01AtanUp = N3.frac (10813639761) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G007082F01AtanH0 = N3.frac (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9a5b689fe4accc2
  have hBridge7 : q11EdgeS002G007082F01AtanP6 = N3.frac (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7f798f8cb59b6b4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43254559043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43254559043 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43254559043 : Int) * (8942884336633870720716785288677979482664154396334177809691053498987442681245234026176835740241448135839262453317935201806733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (386820518553649648962873152550275462946839261275904716828142091160824080171500203947618549085186329467481662144613659437397452823436519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanH0) = N3.frac (386820518553649648962873152550275462946839261275904716828142091160824080171500203947618549085186329467481662144613659437397452823436519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43254559043 : Int) * (42892629161857618424565056678864320229012601942109906426513610572095943958006239081538259687357151717482192694923482746871132401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) = N3.frac (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) / (13 : Rat)) = N3.frac (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((386820518553649648962873152550275462946839261275904716828142091160824080171500203947618549085186329467481662144613659437397452823436519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanH0) - ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) / (13 : Rat))) = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((386820518553649648962873152550275462946839261275904716828142091160824080171500203947618549085186329467481662144613659437397452823436519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1855301760591073959704713885710578229531884872296049415520838109133833016192399980914770744910256639592142359223671070841729219951324852243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6079285061670948060492753069656045505740637374483166500253949596878702194474308100852440345608367056902569036558716515355580408035024147282856949204169985159467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanH0) + ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) / (13 : Rat))) = N3.frac (6079285061670948060492753069656045505740637374483166500253949596878702194474308100852440345608367056902569036558716515355580408035024147282856949204169985159467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10813639761 : Int) * 1099511627776 - (43254559043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G007082F01AtanUp - q11EdgeS002G007082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6079285061670948060492753069656045505740637374483166500253949596878702194474308100852440345608367056902569036558716515355580408035024147282856949204169985159467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanH0) + ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F01AtanUp - q11EdgeS002G007082F01AtanDown)) = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082F01AtanSeries.lo = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eac2744c14afdb7
  have hBridge52 : q11EdgeS002G007082F01AtanSeries.hi = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ede6729824e85074
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanH0) - ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) / (13 : Rat))) = q11EdgeS002G007082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanH0) + ((q11EdgeS002G007082F01AtanDown * q11EdgeS002G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F01AtanUp - q11EdgeS002G007082F01AtanDown)) = q11EdgeS002G007082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d776c102f22f588b : q11EdgeS002G007082F01AtanShifted.lo = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43feceb2937d14bb : q11EdgeS002G007082F01AtanShifted.hi = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanShifted_exact : atanS q11EdgeS002G007082F01AtanReduced = q11EdgeS002G007082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082F01AtanReduced q11EdgeS002G007082F01AtanRatio q11EdgeS002G007082F01AtanIndex q11EdgeS002G007082F01AtanSeries q11EdgeS002G007082F01AtanShifted
    q11EdgeS002G007082F01AtanIndex_exact q11EdgeS002G007082F01AtanRatio_exact q11EdgeS002G007082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01AtanSeries.lo = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eac2744c14afdb7
  have hBridge5 : q11EdgeS002G007082F01AtanSeries.hi = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ede6729824e85074
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082F01AtanSeries.lo) = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082F01AtanSeries.hi) = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082F01AtanShifted.lo = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d776c102f22f588b
  have hBridge17 : q11EdgeS002G007082F01AtanShifted.hi = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43feceb2937d14bb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082F01AtanSeries.lo) = q11EdgeS002G007082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082F01AtanSeries.hi) = q11EdgeS002G007082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0515286834d81b0a : q11EdgeS002G007082F01AtanPositive.lo = N3.frac (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56402682ced55b33 : q11EdgeS002G007082F01AtanPositive.hi = N3.frac (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F01AtanPositive_exact : atanP q11EdgeS002G007082F01AtanMagnitude = q11EdgeS002G007082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082F01AtanMagnitude q11EdgeS002G007082F01AtanReduced q11EdgeS002G007082F01AtanShifted q11EdgeS002G007082F01AtanPositive
    q11EdgeS002G007082F01AtanReduced_exact q11EdgeS002G007082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01AtanMagnitude = N3.frac (4890622208110889979349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (4890622208110889979349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4698226146335889979348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082F01AtanShifted.lo = N3.frac (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d776c102f22f588b
  have hBridge24 : q11EdgeS002G007082F01AtanShifted.hi = N3.frac (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43feceb2937d14bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6079285061811567223941736939718629552956670550725612103590293222369152919720632970827576687966686245315064032399610919467944169363349601347330490015791826137387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F01AtanShifted.hi) = N3.frac (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6079285061670948047635511868759902964986970146508859369597987431867079744914900004554977543395035189163207774330638002982033858614983626349673454941488759115477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F01AtanShifted.lo) = N3.frac (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082F01AtanPositive.lo = N3.frac (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0515286834d81b0a
  have hBridge46 : q11EdgeS002G007082F01AtanPositive.hi = N3.frac (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56402682ced55b33
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F01AtanShifted.hi) = q11EdgeS002G007082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F01AtanShifted.lo) = q11EdgeS002G007082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082F01AtanValue_exact : atanI q11EdgeS002G007082F01AtanArgument = q11EdgeS002G007082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082F01AtanArgument q11EdgeS002G007082F01AtanMagnitude q11EdgeS002G007082F01AtanPositive q11EdgeS002G007082F01AtanValue
    q11EdgeS002G007082F01AtanMagnitude_exact q11EdgeS002G007082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01AtanArgument = N3.frac (4890622208110889979349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (4890622208110889979349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890622208110889979349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F01AtanPositive.lo = N3.frac (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0515286834d81b0a
  have hBridge10 : q11EdgeS002G007082F01AtanPositive.hi = N3.frac (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56402682ced55b33
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1683876560300 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1508469130142887157600409856774608601559189167392035185667433789984625890268212429684859981147345315805203338137150526100980014057124953706657469979194701760112748749737951232 rfl
  have hInt13 : (4516321435180861913003761645881791133323205926366600534821454986331205542200911411858170303615319910991857001544487707973004549578393760974667777214940826617519405974017093057 : Int) * 1099511627776 < ((1683876560300 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1440528468510747053094472741097375474672783651888161883178063403533181046912758876809478045029061739372030475593368341871223812365063196895086200526074136639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G007082F01AtanPositive.lo) = N3.frac (1683876560300) 1099511627776 := root129_rdn_cert (1683876560300 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1683876560302 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1508469415991063897033743558137012512664134870708999383964761002410626751396397441265567201562409830290577514774684451753304097283794574863941313944562951865878453218101428223 rfl
  have hInt17 : (4516321435183544010955255616704319683938480350117540974573500809871692090724264358760829359827020724253299338687488519884745636378300283975830543384449210512883280271367655999 : Int) * 1099511627776 ≤ (1683876560302 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1440528182662570313661139039734971563567837948571197684880736191107180185784573865228770824613997224886656298955834416218899729138393575737802356560705886534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G007082F01AtanPositive.hi) = N3.frac (1683876560302) 1099511627776 := root129_rup_cert (1683876560302 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082F01AtanValue.lo = N3.frac (420969140075) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G007082F01AtanValue.hi = N3.frac (841938280151) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683876560300 : Int) * 274877906944 = (420969140075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082F01AtanPositive.lo) = q11EdgeS002G007082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683876560302 : Int) * 549755813888 = (841938280151 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082F01AtanPositive.hi) = q11EdgeS002G007082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082F01 : EV := ⟨⟨((1801600138713 : Rat) / 1099511627776), ((1801600138719 : Rat) / 1099511627776)⟩, ⟨((1495821618211 : Rat) / 1099511627776), ((373955404553 : Rat) / 274877906944)⟩, ⟨((420969140075 : Rat) / 274877906944), ((841938280151 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G007082F01AtU_exact : edge q11EdgeS002G007082F01U q11EdgeS002G007082Y = q11EdgeS002G007082F01 := by
  refine q11Edge082_exact q11EdgeS002G007082F01U q11EdgeS002G007082Y q11EdgeS002G007082F01LogArgument q11EdgeS002G007082F01AtanArgument q11EdgeS002G007082F01LogValue q11EdgeS002G007082F01AtanValue q11EdgeS002G007082F01
    q11EdgeS002G007082F01LogArgument_exact q11EdgeS002G007082F01AtanArgument_exact q11EdgeS002G007082F01LogValue_exact q11EdgeS002G007082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F01U = N3.frac (4890622208110889979349) (1255646916662387005000) := rfl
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
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (4890622208110889979349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890622208110889979349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082F01LogValue.lo = N3.frac (1495821618211) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G007082F01LogValue.hi = N3.frac (373955404553) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1495821618211 : Int) * (1099511627776 : Int) = (1495821618211 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) = N3.frac (1495821618211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373955404553 : Int) * (274877906944 : Int) = (373955404553 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) = N3.frac (373955404553) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082F01AtanValue.lo = N3.frac (420969140075) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G007082F01AtanValue.hi = N3.frac (841938280151) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1495821618211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396309990435 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) - (1 : Rat)) = N3.frac (396309990435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (276119677050275310580243890176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4890622208110889979349 : Int) * (396309990435 : Int) * (276119677050275310580243890176000 : Int) = (387640488103525077427027907505363 : Int) * 1255646916662387005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) - (1 : Rat))) = N3.frac (387640488103525077427027907505363) (276119677050275310580243890176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078592488477637931954077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (420969140075 : Int) * (1078592488477637931954077696 : Int) = (253102514622619775416015625 : Int) * 251129383332477401 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.lo) = N3.frac (253102514622619775416015625) (1078592488477637931954077696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (276119677050275310580243890176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078592488477637931954077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (276119677050275310580243890176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((387640488103525077427027907505363 : Int) * 1078592488477637931954077696 + (253102514622619775416015625 : Int) * 276119677050275310580243890176000) * (276119677050275310580243890176000 : Int) = (452434731846915739933527907505363 : Int) * 276119677050275310580243890176000 * 1078592488477637931954077696 := rfl
  have hBridge57 : ((q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.lo)) = N3.frac (452434731846915739933527907505363) (276119677050275310580243890176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373955404553 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99077497609 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) - (1 : Rat)) = N3.frac (99077497609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4890622208110889979349 : Int) * (99077497609 : Int) * (345149596312844138225304862720000 : Int) = (484550610130629002335812606876541 : Int) * 1255646916662387005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) - (1 : Rat))) = N3.frac (484550610130629002335812606876541) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (841938280151 : Int) * (2157184976955275863908155392 : Int) = (506205029245840788525078125 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.hi) = N3.frac (506205029245840788525078125) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((484550610130629002335812606876541 : Int) * 2157184976955275863908155392 + (506205029245840788525078125 : Int) * 345149596312844138225304862720000) * (345149596312844138225304862720000 : Int) = (565543414809963528499825106876541 : Int) * 345149596312844138225304862720000 * 2157184976955275863908155392 := rfl
  have hBridge77 : ((q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.hi)) = N3.frac (565543414809963528499825106876541) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (276119677050275310580243890176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1801600138713 : Int) * 276119677050275310580243890176000 ≤ (452434731846915739933527907505363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235629843222206561092501596274688 rfl
  have hInt80 : (452434731846915739933527907505363 : Int) * 1099511627776 < ((1801600138713 : Int)+1) * 276119677050275310580243890176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40489833828068749487742293901311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.lo))) = N3.frac (1801600138713) 1099511627776 := root129_rdn_cert (1801600138713 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345149596312844138225304862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1801600138719 : Int)-1) * 345149596312844138225304862720000 < (565543414809963528499825106876541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18884172212863578946819185442815 rfl
  have hInt84 : (565543414809963528499825106876541 : Int) * 1099511627776 ≤ (1801600138719 : Int) * 345149596312844138225304862720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326265424099980559278485677277184 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.hi))) = N3.frac (1801600138719) 1099511627776 := root129_rup_cert (1801600138719 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082F01.g.lo = N3.frac (1801600138713) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1801600138713 : Int) * 1099511627776 = (1801600138713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.lo))) = q11EdgeS002G007082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082F01.g.hi = N3.frac (1801600138719) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1801600138719 : Int) * 1099511627776 = (1801600138719 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F01AtanValue.hi))) = q11EdgeS002G007082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082F01.l.lo = N3.frac (1495821618211) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1495821618211 : Int) * 1099511627776 = (1495821618211 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.lo) = q11EdgeS002G007082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082F01.l.hi = N3.frac (373955404553) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373955404553 : Int) * 274877906944 = (373955404553 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F01LogValue.hi) = q11EdgeS002G007082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082F01.a.lo = N3.frac (420969140075) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (420969140075 : Int) * 274877906944 = (420969140075 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G007082F01AtanValue.lo = q11EdgeS002G007082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082F01.a.hi = N3.frac (841938280151) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841938280151 : Int) * 549755813888 = (841938280151 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G007082F01AtanValue.hi = q11EdgeS002G007082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082F01_exact : edge (q11EdgeS002G007082X + frequencyEdge 1) q11EdgeS002G007082Y = q11EdgeS002G007082F01 := by
  rw [q11EdgeS002G007082F01U_exact]
  exact q11EdgeS002G007082F01AtU_exact

end Li2Lean.P0.Q11Data
end
