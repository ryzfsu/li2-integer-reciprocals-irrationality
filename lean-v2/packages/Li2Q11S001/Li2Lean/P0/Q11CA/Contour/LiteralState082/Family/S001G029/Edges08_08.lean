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
def q11EdgeS001G029082P08U : Rat := ((14405172075224456239 : Rat) / 12535586291083805000)
def q11EdgeS001G029082P08LogArgument : Rat := ((209841708380233739623505032453226025121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082P08AtanArgument : Rat := ((2057881725032065177 : Rat) / 218189482500000000)
theorem q11EdgeS001G029082P08U_exact : q11EdgeS001G029082X - pinnedEdge 8 = q11EdgeS001G029082P08U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (40 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (14405172075224456239 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 8) = N3.frac (14405172075224456239) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P08U = N3.frac (14405172075224456239) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14405172075224456239 : Int) * 12535586291083805000 = (14405172075224456239 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 8) = q11EdgeS001G029082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P08LogArgument_exact : q11EdgeS001G029082P08U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P08LogArgument := by
  have hBridge1 : q11EdgeS001G029082P08U = N3.frac (14405172075224456239) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14405172075224456239 : Int) * (14405172075224456239 : Int) * (157140923661208226299241533278025000000 : Int) = (207508982516826467117255032453226025121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082P08U * q11EdgeS001G029082P08U) = N3.frac (207508982516826467117255032453226025121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08U ^ 2) = (q11EdgeS001G029082P08U * q11EdgeS001G029082P08U) := pow_two q11EdgeS001G029082P08U
  have hBridge8 : (q11EdgeS001G029082P08U ^ 2) = N3.frac (207508982516826467117255032453226025121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((207508982516826467117255032453226025121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (209841708380233739623505032453226025121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P08U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (209841708380233739623505032453226025121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P08LogArgument = N3.frac (209841708380233739623505032453226025121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209841708380233739623505032453226025121 : Int) * 157140923661208226299241533278025000000 = (209841708380233739623505032453226025121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P08U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P08AtanArgument_exact : q11EdgeS001G029082P08U / q11EdgeS001G029082Y = q11EdgeS001G029082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P08U = N3.frac (14405172075224456239) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218189482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14405172075224456239 : Int) * 2507117258216761 * (218189482500000000 : Int) = (2057881725032065177 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P08U / q11EdgeS001G029082Y) = N3.frac (2057881725032065177) (218189482500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P08AtanArgument = N3.frac (2057881725032065177) (218189482500000000) := rfl
  have hInt10 : (218189482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218189482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2057881725032065177 : Int) * 218189482500000000 = (2057881725032065177 : Int) * 218189482500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P08U / q11EdgeS001G029082Y) = q11EdgeS001G029082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P08LogK : Int := 1
def q11EdgeS001G029082P08LogDown : Rat := ((183532234141 : Rat) / 274877906944)
def q11EdgeS001G029082P08LogUp : Rat := ((734128936565 : Rat) / 1099511627776)
def q11EdgeS001G029082P08LogY : Rat := ((-91345672803 : Rat) / 458410141085)
theorem q11EdgeS001G029082P08LogK_exact : logRed q11EdgeS001G029082P08LogArgument = q11EdgeS001G029082P08LogK := by
  have hBridge1 : q11EdgeS001G029082P08LogArgument = N3.frac (209841708380233739623505032453226025121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7286411939516606016150329298108578719 : Int) * 209841708380233739623505032453226025121 + (9730075996287044016726529819860162044 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P08LogArgument.num = (209841708380233739623505032453226025121 : Int) ∧ q11EdgeS001G029082P08LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-7286411939516606016150329298108578719) (9730075996287044016726529819860162044) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 209841708380233739623505032453226025121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (209841708380233739623505032453226025121 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 209841708380233739623505032453226025121 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314281847322416452598483066556050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209841708380233739623505032453226025121 : Int) * 1 * (314281847322416452598483066556050000000 : Int) = (209841708380233739623505032453226025121 : Int) * 157140923661208226299241533278025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P08LogArgument / pow2z (1 : Int)) = N3.frac (209841708380233739623505032453226025121) (314281847322416452598483066556050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (314281847322416452598483066556050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314281847322416452598483066556049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (209841708380233739623505032453226025121 : Int) * 3 ≤ (4 : Int) * 314281847322416452598483066556050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627602264148964591523417168864521924637 rfl
  have hBridge42 : (q11EdgeS001G029082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (314281847322416452598483066556050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314281847322416452598483066556049999999 rfl
  have hInt45 : (2 : Int) * 314281847322416452598483066556050000000 ≤ (209841708380233739623505032453226025121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961430495868313673548964247578075363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 209841708380233739623505032453226025121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G029082P08LogDown_exact : rdn (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK) = q11EdgeS001G029082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogArgument = N3.frac (209841708380233739623505032453226025121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (314281847322416452598483066556050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209841708380233739623505032453226025121 : Int) * 1 * (314281847322416452598483066556050000000 : Int) = (209841708380233739623505032453226025121 : Int) * 157140923661208226299241533278025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK) = N3.frac (209841708380233739623505032453226025121) (314281847322416452598483066556050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (314281847322416452598483066556050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734128936564 : Int) * 314281847322416452598483066556050000000 ≤ (209841708380233739623505032453226025121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272498211934079492819633062824777360896 rfl
  have hInt18 : (209841708380233739623505032453226025121 : Int) * 1099511627776 < ((734128936564 : Int)+1) * 314281847322416452598483066556050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41783635388336959778850003731272639103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK)) = N3.frac (734128936564) 1099511627776 := root129_rdn_cert (734128936564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P08LogDown = N3.frac (183532234141) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734128936564 : Int) * 274877906944 = (183532234141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK)) = q11EdgeS001G029082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P08LogUp_exact : rup (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK) = q11EdgeS001G029082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogArgument = N3.frac (209841708380233739623505032453226025121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (314281847322416452598483066556050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209841708380233739623505032453226025121 : Int) * 1 * (314281847322416452598483066556050000000 : Int) = (209841708380233739623505032453226025121 : Int) * 157140923661208226299241533278025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK) = N3.frac (209841708380233739623505032453226025121) (314281847322416452598483066556050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (314281847322416452598483066556050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734128936565 : Int)-1) * 314281847322416452598483066556050000000 < (209841708380233739623505032453226025121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272498211934079492819633062824777360895 rfl
  have hInt18 : (209841708380233739623505032453226025121 : Int) * 1099511627776 ≤ (734128936565 : Int) * 314281847322416452598483066556050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41783635388336959778850003731272639104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK)) = N3.frac (734128936565) 1099511627776 := root129_rup_cert (734128936565 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P08LogUp = N3.frac (734128936565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734128936565 : Int) * 1099511627776 = (734128936565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P08LogArgument / pow2z q11EdgeS001G029082P08LogK)) = q11EdgeS001G029082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P08LogY_exact : logCoordinate q11EdgeS001G029082P08LogDown = q11EdgeS001G029082P08LogY := by
  have hBridge1 : q11EdgeS001G029082P08LogDown = N3.frac (183532234141) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183532234141 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91345672803 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P08LogDown - (1 : Rat)) = N3.frac (-91345672803) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183532234141 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458410141085 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P08LogDown + (1 : Rat)) = N3.frac (458410141085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91345672803 : Int) * 274877906944 * (458410141085 : Int) = (-91345672803 : Int) * 274877906944 * (458410141085 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P08LogDown - (1 : Rat)) / (q11EdgeS001G029082P08LogDown + (1 : Rat))) = N3.frac (-91345672803) (458410141085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P08LogDown = ((q11EdgeS001G029082P08LogDown - (1 : Rat)) / (q11EdgeS001G029082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P08LogDown = N3.frac (-91345672803) (458410141085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt23 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91345672803 : Int) * 458410141085 = (-91345672803 : Int) * 458410141085 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P08LogDown = q11EdgeS001G029082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P08LogH0 : Rat := ((415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484 : Rat) / 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625)
def q11EdgeS001G029082P08LogH1 : Rat := ((1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353 : Rat) / 5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875)
def q11EdgeS001G029082P08LogH2 : Rat := ((1910218964117311691326195083679783351733749171115672221428928813223264 : Rat) / 9279515466180591377143153147271966621458658675083970072146695968265625)
def q11EdgeS001G029082P08LogH3 : Rat := ((45566831348439888463406678499256640342571704597 : Rat) / 309111317822478039435237504631196906449380904375)
def q11EdgeS001G029082P08LogH4 : Rat := ((216966792673069114512796 : Rat) / 1891258717046126444795025)
def q11EdgeS001G029082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P08LogP1 : Rat := ((8344031939832733876809 : Rat) / 210139857449569604977225)
def q11EdgeS001G029082P08LogP2 : Rat := ((69622869012948815851256620514887346788022481 : Rat) / 44158759688925434205033929233028129492768700625)
def q11EdgeS001G029082P08LogP3 : Rat := ((580935442786835645662832777506325403681918506104710633529776543129 : Rat) / 9279515466180591377143153147271966621458658675083970072146695968265625)
def q11EdgeS001G029082P08LogP4 : Rat := ((4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361 : Rat) / 1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625)
def q11EdgeS001G029082P08LogP5 : Rat := ((40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049 : Rat) / 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625)
def q11EdgeS001G029082P08LogP6 : Rat := ((337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641 : Rat) / 86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625)
theorem q11EdgeS001G029082P08LogH6_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 6 0 = q11EdgeS001G029082P08LogH6 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P08LogH5_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 5 1 = q11EdgeS001G029082P08LogH5 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8344031939832733876809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210139857449569604977225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH6)) = q11EdgeS001G029082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 5 0 q11EdgeS001G029082P08LogH6 q11EdgeS001G029082P08LogH5 q11EdgeS001G029082P08LogH6_exact hBridge32
theorem q11EdgeS001G029082P08LogH4_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 4 2 = q11EdgeS001G029082P08LogH4 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH4 = N3.frac (216966792673069114512796) (1891258717046126444795025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8344031939832733876809 : Int) * (1 : Int) * (210139857449569604977225 : Int) = (758548358166612170619 : Int) * 210139857449569604977225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH5) = N3.frac (758548358166612170619) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1891258717046126444795025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210139857449569604977225 + (758548358166612170619 : Int) * 9) * (1891258717046126444795025 : Int) = (216966792673069114512796 : Int) * 9 * 210139857449569604977225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH5)) = N3.frac (216966792673069114512796) (1891258717046126444795025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1891258717046126444795025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1891258717046126444795025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216966792673069114512796 : Int) * 1891258717046126444795025 = (216966792673069114512796 : Int) * 1891258717046126444795025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH5)) = q11EdgeS001G029082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 4 1 q11EdgeS001G029082P08LogH5 q11EdgeS001G029082P08LogH4 q11EdgeS001G029082P08LogH5_exact hBridge32
theorem q11EdgeS001G029082P08LogH3_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 3 3 = q11EdgeS001G029082P08LogH3 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH3 = N3.frac (45566831348439888463406678499256640342571704597) (309111317822478039435237504631196906449380904375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P08LogH4 = N3.frac (216966792673069114512796) (1891258717046126444795025) := rfl
  have hInt19 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1891258717046126444795025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44158759688925434205033929233028129492768700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8344031939832733876809 : Int) * (216966792673069114512796 : Int) * (44158759688925434205033929233028129492768700625 : Int) = (201153094216350608338964180889787264257571996 : Int) * 210139857449569604977225 * 1891258717046126444795025 := rfl
  have hBridge23 : ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH4) = N3.frac (201153094216350608338964180889787264257571996) (44158759688925434205033929233028129492768700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44158759688925434205033929233028129492768700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (309111317822478039435237504631196906449380904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44158759688925434205033929233028129492768700625 + (201153094216350608338964180889787264257571996 : Int) * 7) * (309111317822478039435237504631196906449380904375 : Int) = (45566831348439888463406678499256640342571704597 : Int) * 7 * 44158759688925434205033929233028129492768700625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH4)) = N3.frac (45566831348439888463406678499256640342571704597) (309111317822478039435237504631196906449380904375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (309111317822478039435237504631196906449380904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309111317822478039435237504631196906449380904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45566831348439888463406678499256640342571704597 : Int) * 309111317822478039435237504631196906449380904375 = (45566831348439888463406678499256640342571704597 : Int) * 309111317822478039435237504631196906449380904375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH4)) = q11EdgeS001G029082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 3 2 q11EdgeS001G029082P08LogH4 q11EdgeS001G029082P08LogH3 q11EdgeS001G029082P08LogH4_exact hBridge32
theorem q11EdgeS001G029082P08LogH2_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 2 4 = q11EdgeS001G029082P08LogH2 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH2 = N3.frac (1910218964117311691326195083679783351733749171115672221428928813223264) (9279515466180591377143153147271966621458658675083970072146695968265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P08LogH3 = N3.frac (45566831348439888463406678499256640342571704597) (309111317822478039435237504631196906449380904375) := rfl
  have hInt19 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (309111317822478039435237504631196906449380904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8344031939832733876809 : Int) * (45566831348439888463406678499256640342571704597 : Int) * (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) = (54315870881193415897564454225390027442017436098878206999589619570139 : Int) * 210139857449569604977225 * 309111317822478039435237504631196906449380904375 := rfl
  have hBridge23 : ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH3) = N3.frac (54315870881193415897564454225390027442017436098878206999589619570139) (9279515466180591377143153147271966621458658675083970072146695968265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9279515466180591377143153147271966621458658675083970072146695968265625 + (54315870881193415897564454225390027442017436098878206999589619570139 : Int) * 5) * (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) = (1910218964117311691326195083679783351733749171115672221428928813223264 : Int) * 5 * 9279515466180591377143153147271966621458658675083970072146695968265625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH3)) = N3.frac (1910218964117311691326195083679783351733749171115672221428928813223264) (9279515466180591377143153147271966621458658675083970072146695968265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1910218964117311691326195083679783351733749171115672221428928813223264 : Int) * 9279515466180591377143153147271966621458658675083970072146695968265625 = (1910218964117311691326195083679783351733749171115672221428928813223264 : Int) * 9279515466180591377143153147271966621458658675083970072146695968265625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH3)) = q11EdgeS001G029082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 2 3 q11EdgeS001G029082P08LogH3 q11EdgeS001G029082P08LogH2 q11EdgeS001G029082P08LogH3_exact hBridge32
theorem q11EdgeS001G029082P08LogH1_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 1 5 = q11EdgeS001G029082P08LogH1 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH1 = N3.frac (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353) (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P08LogH2 = N3.frac (1910218964117311691326195083679783351733749171115672221428928813223264) (9279515466180591377143153147271966621458658675083970072146695968265625) := rfl
  have hInt19 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8344031939832733876809 : Int) * (1910218964117311691326195083679783351733749171115672221428928813223264 : Int) * (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) = (15938928048669047738787362070957973106114576264030406277885606288820901330128388093988884576 : Int) * 210139857449569604977225 * 9279515466180591377143153147271966621458658675083970072146695968265625 := rfl
  have hBridge23 : ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH2) = N3.frac (15938928048669047738787362070957973106114576264030406277885606288820901330128388093988884576) (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 + (15938928048669047738787362070957973106114576264030406277885606288820901330128388093988884576 : Int) * 3) * (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 : Int) = (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353 : Int) * 3 * 1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH2)) = N3.frac (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353) (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353 : Int) * 5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 = (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353 : Int) * 5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH2)) = q11EdgeS001G029082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 1 4 q11EdgeS001G029082P08LogH2 q11EdgeS001G029082P08LogH1 q11EdgeS001G029082P08LogH2_exact hBridge32
theorem q11EdgeS001G029082P08LogH0_exact : hsum (q11EdgeS001G029082P08LogY ^ 2) 0 6 = q11EdgeS001G029082P08LogH0 := by
  have hBridge1 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt2 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge6 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge8 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P08LogH0 = N3.frac (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P08LogH1 = N3.frac (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353) (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875) := rfl
  have hInt19 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8344031939832733876809 : Int) * (1997812841410273053895515716456095345519568942839280817370446008502051869621138729932842044353 : Int) * (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) = (5556604719511768865660544027358602685476465761358825166024711841491501386971592940110115603919226866090835605369859 : Int) * 210139857449569604977225 * 5849988171792797732037460890729664278603675642141568795610367568906767496892260696952626171875 := rfl
  have hBridge23 : ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH1) = N3.frac (5556604719511768865660544027358602685476465761358825166024711841491501386971592940110115603919226866090835605369859) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 + (5556604719511768865660544027358602685476465761358825166024711841491501386971592940110115603919226866090835605369859 : Int) * 1) * (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) = (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484 : Int) * 1 * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH1)) = N3.frac (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484 : Int) * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 = (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484 : Int) * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P08LogY ^ 2) * q11EdgeS001G029082P08LogH1)) = q11EdgeS001G029082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 0 5 q11EdgeS001G029082P08LogH1 q11EdgeS001G029082P08LogH0 q11EdgeS001G029082P08LogH1_exact hBridge32
theorem q11EdgeS001G029082P08LogP0_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P08LogP0 := by
  have hBridge1 : q11EdgeS001G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P08LogP1_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P08LogP1 := by
  have hBridge1 : q11EdgeS001G029082P08LogP1 = N3.frac (8344031939832733876809) (210139857449569604977225) := rfl
  have hBridge2 : q11EdgeS001G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt4 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge8 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge10 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8344031939832733876809 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 1 * 210139857449569604977225 := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogP0 * (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8344031939832733876809 : Int) * 210139857449569604977225 = (8344031939832733876809 : Int) * 210139857449569604977225 := rfl
  have hBridge19 : (q11EdgeS001G029082P08LogP0 * (q11EdgeS001G029082P08LogY ^ 2)) = q11EdgeS001G029082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 0 q11EdgeS001G029082P08LogP0 q11EdgeS001G029082P08LogP1 q11EdgeS001G029082P08LogP0_exact hBridge19
theorem q11EdgeS001G029082P08LogP2_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P08LogP2 := by
  have hBridge1 : q11EdgeS001G029082P08LogP2 = N3.frac (69622869012948815851256620514887346788022481) (44158759688925434205033929233028129492768700625) := rfl
  have hBridge2 : q11EdgeS001G029082P08LogP1 = N3.frac (8344031939832733876809) (210139857449569604977225) := rfl
  have hBridge3 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt4 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge8 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge10 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge9.trans hBridge8
  have hInt11 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44158759688925434205033929233028129492768700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8344031939832733876809 : Int) * (8344031939832733876809 : Int) * (44158759688925434205033929233028129492768700625 : Int) = (69622869012948815851256620514887346788022481 : Int) * 210139857449569604977225 * 210139857449569604977225 := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogP1 * (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (69622869012948815851256620514887346788022481) (44158759688925434205033929233028129492768700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44158759688925434205033929233028129492768700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44158759688925434205033929233028129492768700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69622869012948815851256620514887346788022481 : Int) * 44158759688925434205033929233028129492768700625 = (69622869012948815851256620514887346788022481 : Int) * 44158759688925434205033929233028129492768700625 := rfl
  have hBridge19 : (q11EdgeS001G029082P08LogP1 * (q11EdgeS001G029082P08LogY ^ 2)) = q11EdgeS001G029082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 1 q11EdgeS001G029082P08LogP1 q11EdgeS001G029082P08LogP2 q11EdgeS001G029082P08LogP1_exact hBridge19
theorem q11EdgeS001G029082P08LogP3_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P08LogP3 := by
  have hBridge1 : q11EdgeS001G029082P08LogP3 = N3.frac (580935442786835645662832777506325403681918506104710633529776543129) (9279515466180591377143153147271966621458658675083970072146695968265625) := rfl
  have hBridge2 : q11EdgeS001G029082P08LogP2 = N3.frac (69622869012948815851256620514887346788022481) (44158759688925434205033929233028129492768700625) := rfl
  have hBridge3 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt4 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge8 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge10 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge9.trans hBridge8
  have hInt11 : (44158759688925434205033929233028129492768700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69622869012948815851256620514887346788022481 : Int) * (8344031939832733876809 : Int) * (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) = (580935442786835645662832777506325403681918506104710633529776543129 : Int) * 44158759688925434205033929233028129492768700625 * 210139857449569604977225 := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogP2 * (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (580935442786835645662832777506325403681918506104710633529776543129) (9279515466180591377143153147271966621458658675083970072146695968265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580935442786835645662832777506325403681918506104710633529776543129 : Int) * 9279515466180591377143153147271966621458658675083970072146695968265625 = (580935442786835645662832777506325403681918506104710633529776543129 : Int) * 9279515466180591377143153147271966621458658675083970072146695968265625 := rfl
  have hBridge19 : (q11EdgeS001G029082P08LogP2 * (q11EdgeS001G029082P08LogY ^ 2)) = q11EdgeS001G029082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 2 q11EdgeS001G029082P08LogP2 q11EdgeS001G029082P08LogP3 q11EdgeS001G029082P08LogP2_exact hBridge19
theorem q11EdgeS001G029082P08LogP4_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P08LogP4 := by
  have hBridge1 : q11EdgeS001G029082P08LogP4 = N3.frac (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361) (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625) := rfl
  have hBridge2 : q11EdgeS001G029082P08LogP3 = N3.frac (580935442786835645662832777506325403681918506104710633529776543129) (9279515466180591377143153147271966621458658675083970072146695968265625) := rfl
  have hBridge3 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt4 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge8 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge10 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge9.trans hBridge8
  have hInt11 : (9279515466180591377143153147271966621458658675083970072146695968265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580935442786835645662832777506325403681918506104710633529776543129 : Int) * (8344031939832733876809 : Int) * (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) = (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361 : Int) * 9279515466180591377143153147271966621458658675083970072146695968265625 * 210139857449569604977225 := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogP3 * (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361) (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361 : Int) * 1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 = (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361 : Int) * 1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 := rfl
  have hBridge19 : (q11EdgeS001G029082P08LogP3 * (q11EdgeS001G029082P08LogY ^ 2)) = q11EdgeS001G029082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 3 q11EdgeS001G029082P08LogP3 q11EdgeS001G029082P08LogP4 q11EdgeS001G029082P08LogP3_exact hBridge19
theorem q11EdgeS001G029082P08LogP5_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P08LogP5 := by
  have hBridge1 : q11EdgeS001G029082P08LogP5 = N3.frac (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := rfl
  have hBridge2 : q11EdgeS001G029082P08LogP4 = N3.frac (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361) (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625) := rfl
  have hBridge3 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt4 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge8 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge10 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge9.trans hBridge8
  have hInt11 : (1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4847343889594228419601998182931183308142915896660797924808757202557764281830282561395361 : Int) * (8344031939832733876809 : Int) * (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) = (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049 : Int) * 1949996057264265910679153630243221426201225214047189598536789189635589165630753565650875390625 * 210139857449569604977225 := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogP4 * (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049 : Int) * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 = (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049 : Int) * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 := rfl
  have hBridge19 : (q11EdgeS001G029082P08LogP4 * (q11EdgeS001G029082P08LogY ^ 2)) = q11EdgeS001G029082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 4 q11EdgeS001G029082P08LogP4 q11EdgeS001G029082P08LogP5 q11EdgeS001G029082P08LogP4_exact hBridge19
theorem q11EdgeS001G029082P08LogP6_exact : (q11EdgeS001G029082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P08LogP6 := by
  have hBridge1 : q11EdgeS001G029082P08LogP6 = N3.frac (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641) (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625) := rfl
  have hBridge2 : q11EdgeS001G029082P08LogP5 = N3.frac (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := rfl
  have hBridge3 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hInt4 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge8 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge10 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge9.trans hBridge8
  have hInt11 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40446392238127279152628785612364015277883426865776201346685171238615616125224403810849739465961644526118083049 : Int) * (8344031939832733876809 : Int) * (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 : Int) = (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641 : Int) * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 * 210139857449569604977225 := rfl
  have hBridge15 : (q11EdgeS001G029082P08LogP5 * (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641) (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641 : Int) * 86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 = (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641 : Int) * 86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 := rfl
  have hBridge19 : (q11EdgeS001G029082P08LogP5 * (q11EdgeS001G029082P08LogY ^ 2)) = q11EdgeS001G029082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08LogY ^ 2) 5 q11EdgeS001G029082P08LogP5 q11EdgeS001G029082P08LogP6 q11EdgeS001G029082P08LogP5_exact hBridge19
def q11EdgeS001G029082P08LogPositive : QI := ⟨((39748784287 : Rat) / 137438953472), ((317990277875 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P08LogPositive_exact : logPos q11EdgeS001G029082P08LogArgument q11EdgeS001G029082P08LogK = q11EdgeS001G029082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P08LogArgument q11EdgeS001G029082P08LogK q11EdgeS001G029082P08LogDown q11EdgeS001G029082P08LogUp q11EdgeS001G029082P08LogY q11EdgeS001G029082P08LogH0 q11EdgeS001G029082P08LogP6 q11EdgeS001G029082P08LogPositive
    q11EdgeS001G029082P08LogDown_exact q11EdgeS001G029082P08LogUp_exact q11EdgeS001G029082P08LogY_exact q11EdgeS001G029082P08LogH0_exact q11EdgeS001G029082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08LogDown = N3.frac (183532234141) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G029082P08LogUp = N3.frac (734128936565) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P08LogY = N3.frac (-91345672803) (458410141085) := rfl
  have hBridge7 : q11EdgeS001G029082P08LogH0 = N3.frac (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484) (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625) := rfl
  have hBridge8 : q11EdgeS001G029082P08LogP6 = N3.frac (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641) (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183532234141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183532234140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458410141085 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458410141084 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91345672803 : Int) * 1 < (0 : Int) * 458410141085 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91345672802 rfl
  have hBridge16 : q11EdgeS001G029082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082P08LogY) = N3.frac (91345672803) (458410141085) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91345672803) (458410141085))
  have hInt18 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91345672803 : Int) * (415328498220247375717194906642498751573781372042061740667935576315028241609434003369172095229441072300894101708885484 : Int) * (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) = (-37938461104188084611982293403143822255594614524010583716577881827555806209759788589782793827826481402966938979052456579260291652 : Int) * 458410141085 * 409771893500735606851534362615140148888304906280702915501910864473536740222462410429061979625521845434803266103515625 := rfl
  have hBridge22 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0) = N3.frac (-37938461104188084611982293403143822255594614524010583716577881827555806209759788589782793827826481402966938979052456579260291652) (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37938461104188084611982293403143822255594614524010583716577881827555806209759788589782793827826481402966938979052456579260291652 : Int) * (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) = (-75876922208376169223964586806287644511189229048021167433155763655111612419519577179565587655652962805933877958104913158520583304 : Int) * 1 * 187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) = N3.frac (-75876922208376169223964586806287644511189229048021167433155763655111612419519577179565587655652962805933877958104913158520583304) (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39473425543218269400186110810941270650810974227852409251501705349364865011490176429648528306847121179189410869891167667656026715931307203428389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91345672803 : Int) * (337485988685936791808096618431096549839576881612484861552743920823087400379760255362089793434317382356951654187841966963713197110641 : Int) * (39473425543218269400186110810941270650810974227852409251501705349364865011490176429648528306847121179189410869891167667656026715931307203428389892578125 : Int) = (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * 458410141085 * 86109407287084798110484870297732040521118730625021921468301116891214826060614824431853631768018767453287678547150018199855389257070556640625 := rfl
  have hBridge32 : ((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) = N3.frac (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723) (39473425543218269400186110810941270650810974227852409251501705349364865011490176429648528306847121179189410869891167667656026715931307203428389892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458410141085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91345672803 : Int) * (-91345672803 : Int) * (210139857449569604977225 : Int) = (8344031939832733876809 : Int) * 458410141085 * 458410141085 := rfl
  have hBridge37 : (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) = N3.frac (8344031939832733876809) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082P08LogY ^ 2) = (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogY) := pow_two q11EdgeS001G029082P08LogY
  have hBridge39 : (q11EdgeS001G029082P08LogY ^ 2) = N3.frac (8344031939832733876809) (210139857449569604977225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210139857449569604977225 - (8344031939832733876809 : Int) * 1) * (210139857449569604977225 : Int) = (201795825509736871100416 : Int) * 1 * 210139857449569604977225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2)) = N3.frac (201795825509736871100416) (210139857449569604977225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39473425543218269400186110810941270650810974227852409251501705349364865011490176429648528306847121179189410869891167667656026715931307203428389892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210139857449569604977225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37906052615946413040060246804158045301638228344270304058952453228068771778854344064235536997475927013793922454078799253430013000220895975833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201795825509736871100416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * 210139857449569604977225 * (37906052615946413040060246804158045301638228344270304058952453228068771778854344064235536997475927013793922454078799253430013000220895975833600000000000 : Int) = (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * 39473425543218269400186110810941270650810974227852409251501705349364865011490176429648528306847121179189410869891167667656026715931307203428389892578125 * (201795825509736871100416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))) = N3.frac (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723) (37906052615946413040060246804158045301638228344270304058952453228068771778854344064235536997475927013793922454078799253430013000220895975833600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37906052615946413040060246804158045301638228344270304058952453228068771778854344064235536997475927013793922454078799253430013000220895975833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) = (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * 1 * 37906052615946413040060246804158045301638228344270304058952453228068771778854344064235536997475927013793922454078799253430013000220895975833600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2)))) = N3.frac (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723) (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G029082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G029082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G029082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734128936565 : Int) * 274877906944 - (183532234141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G029082P08LogUp - q11EdgeS001G029082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734128936564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183532234141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734128936564 : Int) = (1 : Int) * 1099511627776 * (183532234141 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082P08LogUp - q11EdgeS001G029082P08LogDown) / q11EdgeS001G029082P08LogDown) = N3.frac (1) (734128936564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3790605261594641304006024680415804530163822834427030405895245322806877177885434406423553699747592701379392245407879925343001300022089597583360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75876922208376169223964586806287644511189229048021167433155763655111612419519577179565587655652962805933877958104913158520583304 : Int) * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 - (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * 187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125) * (3790605261594641304006024680415804530163822834427030405895245322806877177885434406423553699747592701379392245407879925343001300022089597583360000000000 : Int) = (-1531164621583312529032196330110928746051609647898984225018721433989367890212324506100682362983391231876379313147836099562237472938254003660512022824791 : Int) * 187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) = N3.frac (-1531164621583312529032196330110928746051609647898984225018721433989367890212324506100682362983391231876379313147836099562237472938254003660512022824791) (3790605261594641304006024680415804530163822834427030405895245322806877177885434406423553699747592701379392245407879925343001300022089597583360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3790605261594641304006024680415804530163822834427030405895245322806877177885434406423553699747592701379392245407879925343001300022089597583360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1531164621583312529032196330110928746051609647898984225018721433989367890212324506100682362983391231876379313147836099562237472938254003660512022824791 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3790605261594641304006024680415804530163822834427030405895245322806877177885434406423553699747592701379392245407879925343001300022089597583360000000000) * (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 : Int) = (53529430083335304200801857027854943494640395296059126138898278196283640303395586137370756252808294415781711027601488966318365872781301826564012927427760285669 : Int) * 3790605261594641304006024680415804530163822834427030405895245322806877177885434406423553699747592701379392245407879925343001300022089597583360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogK : Rat) * L2.lo)) = N3.frac (53529430083335304200801857027854943494640395296059126138898278196283640303395586137370756252808294415781711027601488966318365872781301826564012927427760285669) (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75876922208376169223964586806287644511189229048021167433155763655111612419519577179565587655652962805933877958104913158520583304 : Int) * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 + (30827884698102542112041924473417684642148171967737109203187700718353080123361438229889180561357013280433550755932217014939281077201657775596723 : Int) * 187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125) * (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) = (-7655823046260793248955897426470794783422678955198577189619388763571438014355462283780535355138595036667870004872078985946753334812707863899244562930509 : Int) * 187843591512339804088094959815131945208935757994634726108201792970408291334309987850895477464344864632517728383731395870751953125 * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) = N3.frac (-7655823046260793248955897426470794783422678955198577189619388763571438014355462283780535355138595036667870004872078985946753334812707863899244562930509) (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734128936564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7655823046260793248955897426470794783422678955198577189619388763571438014355462283780535355138595036667870004872078985946753334812707863899244562930509 : Int) * 734128936564 + (1 : Int) * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000) * (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) = (-7655823046234976222322019582022877504851529326059465414657727109424217404493815361954996103921130927867112686482888243497206541733881973288044562930509 : Int) * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 * 734128936564 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogUp - q11EdgeS001G029082P08LogDown) / q11EdgeS001G029082P08LogDown)) = N3.frac (-7655823046234976222322019582022877504851529326059465414657727109424217404493815361954996103921130927867112686482888243497206541733881973288044562930509) (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7655823046234976222322019582022877504851529326059465414657727109424217404493815361954996103921130927867112686482888243497206541733881973288044562930509 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000) * (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 : Int) = (53529430685694546611523684125899273884548100733925676266698074824162128570947181793254057980203337419169422431459205937225375483957351090638530092403897473051 : Int) * 18953026307973206520030123402079022650819114172135152029476226614034385889427172032117768498737963506896961227039399626715006500110447987916800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogUp - q11EdgeS001G029082P08LogDown) / q11EdgeS001G029082P08LogDown)) + ((q11EdgeS001G029082P08LogK : Rat) * L2.hi)) = N3.frac (53529430685694546611523684125899273884548100733925676266698074824162128570947181793254057980203337419169422431459205937225375483957351090638530092403897473051) (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317990274296 : Int) * 185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 ≤ (53529430083335304200801857027854943494640395296059126138898278196283640303395586137370756252808294415781711027601488966318365872781301826564012927427760285669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47785673314646221763098773900883816497755075982593443693482433835570734181592440147007403954357180027318469313391676853202451700661007826803668345848955142144 rfl
  have hInt115 : (53529430083335304200801857027854943494640395296059126138898278196283640303395586137370756252808294415781711027601488966318365872781301826564012927427760285669 : Int) * 1099511627776 < ((317990274296 : Int)+1) * 185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137302474224154623159070399947544139076650335854663900344371341692108815519844786729142679041130744844722167669414960126436283651980085805196331654151044857855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogK : Rat) * L2.lo))) = N3.frac (317990274296) 1099511627776 := root129_rdn_cert (317990274296 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317990277875 : Int)-1) * 185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 < (53529430685694546611523684125899273884548100733925676266698074824162128570947181793254057980203337419169422431459205937225375483957351090638530092403897473051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103384908416153557945342797441024739668968881954471696013105972387915044105614110667486790946904435956835857412310736418462127998167238754969003440918103064575 rfl
  have hInt119 : (53529430685694546611523684125899273884548100733925676266698074824162128570947181793254057980203337419169422431459205937225375483957351090638530092403897473051 : Int) * 1099511627776 ≤ (317990277875 : Int) * 185088147538800844922169173848427955574405411837257344037853775527679549701437226876150082995487924872040636982806636979638735352641093632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81703239122647286976826376407403215905436529882785648024747803139764505595823116208663292048583488915204779570495900561176607354473854877030996559081896935424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogUp - q11EdgeS001G029082P08LogDown) / q11EdgeS001G029082P08LogDown)) + ((q11EdgeS001G029082P08LogK : Rat) * L2.hi))) = N3.frac (317990277875) 1099511627776 := root129_rup_cert (317990277875 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082P08LogPositive.lo = N3.frac (39748784287) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G029082P08LogPositive.hi = N3.frac (317990277875) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317990274296 : Int) * 137438953472 = (39748784287 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogK : Rat) * L2.lo))) = q11EdgeS001G029082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317990277875 : Int) * 1099511627776 = (317990277875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082P08LogY * q11EdgeS001G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P08LogY) * q11EdgeS001G029082P08LogP6) / ((1 : Rat) - (q11EdgeS001G029082P08LogY ^ 2))))) + ((q11EdgeS001G029082P08LogUp - q11EdgeS001G029082P08LogDown) / q11EdgeS001G029082P08LogDown)) + ((q11EdgeS001G029082P08LogK : Rat) * L2.hi))) = q11EdgeS001G029082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082P08LogValue : QI := ⟨((39748784287 : Rat) / 137438953472), ((317990277875 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P08LogValue_exact : logI q11EdgeS001G029082P08LogArgument = q11EdgeS001G029082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P08LogArgument q11EdgeS001G029082P08LogK q11EdgeS001G029082P08LogPositive q11EdgeS001G029082P08LogValue q11EdgeS001G029082P08LogK_exact q11EdgeS001G029082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08LogArgument = N3.frac (209841708380233739623505032453226025121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (209841708380233739623505032453226025121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209841708380233739623505032453226025120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P08LogPositive.lo = N3.frac (39748784287) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G029082P08LogPositive.hi = N3.frac (317990277875) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082P08LogValue.lo = N3.frac (39748784287) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G029082P08LogValue.hi = N3.frac (317990277875) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39748784287 : Int) * 137438953472 = (39748784287 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G029082P08LogPositive.lo = q11EdgeS001G029082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317990277875 : Int) * 1099511627776 = (317990277875 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082P08LogPositive.hi = q11EdgeS001G029082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P08AtanMagnitude : Rat := ((2057881725032065177 : Rat) / 218189482500000000)
def q11EdgeS001G029082P08AtanReduced : Rat := ((218189482500000000 : Rat) / 2057881725032065177)
def q11EdgeS001G029082P08AtanRatio : Rat := ((218189482500000000 : Rat) / 2057881725032065177)
def q11EdgeS001G029082P08AtanDown : Rat := ((58288547429 : Rat) / 549755813888)
def q11EdgeS001G029082P08AtanUp : Rat := ((116577094859 : Rat) / 1099511627776)
def q11EdgeS001G029082P08AtanIndex : Nat := 0
theorem q11EdgeS001G029082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P08AtanArgument = q11EdgeS001G029082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P08AtanArgument = N3.frac (2057881725032065177) (218189482500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218189482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218189482499999999 rfl
  have hInt5 : (0 : Int) * 218189482500000000 ≤ (2057881725032065177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2057881725032065177 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P08AtanMagnitude = N3.frac (2057881725032065177) (218189482500000000) := rfl
  have hInt8 : (218189482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218189482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2057881725032065177 : Int) * 218189482500000000 = (2057881725032065177 : Int) * 218189482500000000 := rfl
  have hBridge11 : q11EdgeS001G029082P08AtanArgument = q11EdgeS001G029082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P08AtanMagnitude = q11EdgeS001G029082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P08AtanMagnitude = N3.frac (2057881725032065177) (218189482500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218189482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218189482499999999 rfl
  have hInt5 : (1 : Int) * 218189482500000000 < (2057881725032065177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839692242532065176 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218189482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218189482500000000 * (2057881725032065177 : Int) = (218189482500000000 : Int) * 1 * (2057881725032065177 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P08AtanMagnitude) = N3.frac (218189482500000000) (2057881725032065177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P08AtanReduced = N3.frac (218189482500000000) (2057881725032065177) := rfl
  have hInt14 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218189482500000000 : Int) * 2057881725032065177 = (218189482500000000 : Int) * 2057881725032065177 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P08AtanMagnitude) = q11EdgeS001G029082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P08AtanIndex_exact : atIdx q11EdgeS001G029082P08AtanReduced = q11EdgeS001G029082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P08AtanReduced = N3.frac (218189482500000000) (2057881725032065177) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2057881725032065177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057881725032065176 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218189482500000000 : Int) * 8 < (1 : Int) * 2057881725032065177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312365865032065176 rfl
  have hBridge13 : q11EdgeS001G029082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P08AtanIndex]
theorem q11EdgeS001G029082P08AtanRatio_exact : (q11EdgeS001G029082P08AtanReduced - (q11EdgeS001G029082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P08AtanReduced * ((q11EdgeS001G029082P08AtanIndex : Rat) / 4)) = q11EdgeS001G029082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P08AtanReduced = N3.frac (218189482500000000) (2057881725032065177) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218189482500000000 : Int) * 1 - (0 : Int) * 2057881725032065177) * (2057881725032065177 : Int) = (218189482500000000 : Int) * 2057881725032065177 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P08AtanReduced - ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (218189482500000000) (2057881725032065177) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218189482500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2057881725032065177 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P08AtanReduced * ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P08AtanReduced * ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218189482500000000 : Int) * 1 * (2057881725032065177 : Int) = (218189482500000000 : Int) * 2057881725032065177 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P08AtanReduced - ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P08AtanReduced * ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218189482500000000) (2057881725032065177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P08AtanRatio = N3.frac (218189482500000000) (2057881725032065177) := rfl
  have hInt35 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2057881725032065177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218189482500000000 : Int) * 2057881725032065177 = (218189482500000000 : Int) * 2057881725032065177 := rfl
  have hBridge38 : ((q11EdgeS001G029082P08AtanReduced - ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P08AtanReduced * ((q11EdgeS001G029082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P08AtanDown_exact : rdn q11EdgeS001G029082P08AtanRatio = q11EdgeS001G029082P08AtanDown := by
  have hBridge1 : q11EdgeS001G029082P08AtanRatio = N3.frac (218189482500000000) (2057881725032065177) := rfl
  have hInt2 : 0 < (2057881725032065177 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116577094858 : Int) * 2057881725032065177 ≤ (218189482500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1570330689232440134 rfl
  have hInt4 : (218189482500000000 : Int) * 1099511627776 < ((116577094858 : Int)+1) * 2057881725032065177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487551035799625042 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P08AtanRatio) = N3.frac (116577094858) 1099511627776 := root129_rdn_cert (116577094858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116577094858 : Int) * 549755813888 = (58288547429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P08AtanRatio) = q11EdgeS001G029082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P08AtanUp_exact : rup q11EdgeS001G029082P08AtanRatio = q11EdgeS001G029082P08AtanUp := by
  have hBridge1 : q11EdgeS001G029082P08AtanRatio = N3.frac (218189482500000000) (2057881725032065177) := rfl
  have hInt2 : 0 < (2057881725032065177 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116577094859 : Int)-1) * 2057881725032065177 < (218189482500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570330689232440133 rfl
  have hInt4 : (218189482500000000 : Int) * 1099511627776 ≤ (116577094859 : Int) * 2057881725032065177 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487551035799625043 rfl
  have hBridge5 : (rup q11EdgeS001G029082P08AtanRatio) = N3.frac (116577094859) 1099511627776 := root129_rup_cert (116577094859 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P08AtanUp = N3.frac (116577094859) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116577094859 : Int) * 1099511627776 = (116577094859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P08AtanRatio) = q11EdgeS001G029082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P08AtanH0 : Rat := ((1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G029082P08AtanH1 : Rat := ((1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G029082P08AtanH2 : Rat := ((2711335793566190799080388235187632265097815963486708760916248634754105131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G029082P08AtanH3 : Rat := ((8964701324085564655504833564567469245891393646159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G029082P08AtanH4 : Rat := ((3293968011087785187851615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G029082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P08AtanP1 : Rat := ((3397554761382782510041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G029082P08AtanP2 : Rat := ((11543378356594816199981182160395288265821681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G029082P08AtanP3 : Rat := ((39219260097891676869856310870097123613832445361714218084497998921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G029082P08AtanP4 : Rat := ((133249583883501639633675697826960635632442119861321544997540433089918231939422089665761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G029082P08AtanP5 : Rat := ((452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G029082P08AtanP6 : Rat := ((1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G029082P08AtanH6_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 6 0 = q11EdgeS001G029082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P08AtanH5_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 5 1 = q11EdgeS001G029082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3397554761382782510041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH6)) = q11EdgeS001G029082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P08AtanDown ^ 2) 5 0 q11EdgeS001G029082P08AtanH6 q11EdgeS001G029082P08AtanH5 q11EdgeS001G029082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe38cd725ec199bd : q11EdgeS001G029082P08AtanH4 = N3.frac (3293968011087785187851615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanH4_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 4 2 = q11EdgeS001G029082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH4 = N3.frac (3293968011087785187851615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe38cd725ec199bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3397554761382782510041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3397554761382782510041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH5) = N3.frac (-3397554761382782510041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3397554761382782510041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293968011087785187851615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH5)) = N3.frac (3293968011087785187851615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293968011087785187851615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293968011087785187851615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH5)) = q11EdgeS001G029082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P08AtanDown ^ 2) 4 1 q11EdgeS001G029082P08AtanH5 q11EdgeS001G029082P08AtanH4 q11EdgeS001G029082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_036a5e7e455494f4 : q11EdgeS001G029082P08AtanH3 = N3.frac (8964701324085564655504833564567469245891393646159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanH3_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 3 3 = q11EdgeS001G029082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH3 = N3.frac (8964701324085564655504833564567469245891393646159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_036a5e7e455494f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P08AtanH4 = N3.frac (3293968011087785187851615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe38cd725ec199bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3397554761382782510041 : Int) * (3293968011087785187851615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11191436699913878697209476837790276889955566215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH4) = N3.frac (-11191436699913878697209476837790276889955566215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11191436699913878697209476837790276889955566215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8964701324085564655504833564567469245891393646159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH4)) = N3.frac (8964701324085564655504833564567469245891393646159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8964701324085564655504833564567469245891393646159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8964701324085564655504833564567469245891393646159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH4)) = q11EdgeS001G029082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P08AtanDown ^ 2) 3 2 q11EdgeS001G029082P08AtanH4 q11EdgeS001G029082P08AtanH3 q11EdgeS001G029082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a934803ab7e26b0b : q11EdgeS001G029082P08AtanH2 = N3.frac (2711335793566190799080388235187632265097815963486708760916248634754105131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanH2_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 2 4 = q11EdgeS001G029082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH2 = N3.frac (2711335793566190799080388235187632265097815963486708760916248634754105131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a934803ab7e26b0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P08AtanH3 = N3.frac (8964701324085564655504833564567469245891393646159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_036a5e7e455494f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3397554761382782510041 : Int) * (8964701324085564655504833564567469245891393646159 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4351151952574492148755017254813962814564637898552862985622191574083217 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH3) = N3.frac (-4351151952574492148755017254813962814564637898552862985622191574083217) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4351151952574492148755017254813962814564637898552862985622191574083217 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2711335793566190799080388235187632265097815963486708760916248634754105131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH3)) = N3.frac (2711335793566190799080388235187632265097815963486708760916248634754105131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2711335793566190799080388235187632265097815963486708760916248634754105131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2711335793566190799080388235187632265097815963486708760916248634754105131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH3)) = q11EdgeS001G029082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P08AtanDown ^ 2) 2 3 q11EdgeS001G029082P08AtanH3 q11EdgeS001G029082P08AtanH2 q11EdgeS001G029082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e9d5ea06921c4f7 : q11EdgeS001G029082P08AtanH1 = N3.frac (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanH1_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 1 5 = q11EdgeS001G029082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH1 = N3.frac (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e9d5ea06921c4f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P08AtanH2 = N3.frac (2711335793566190799080388235187632265097815963486708760916248634754105131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a934803ab7e26b0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3397554761382782510041 : Int) * (2711335793566190799080388235187632265097815963486708760916248634754105131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-9211911835138376638675240602937238253802186874479889823761932456914026563516394479872977120371 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH2) = N3.frac (-9211911835138376638675240602937238253802186874479889823761932456914026563516394479872977120371) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-9211911835138376638675240602937238253802186874479889823761932456914026563516394479872977120371 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH2)) = N3.frac (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH2)) = q11EdgeS001G029082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P08AtanDown ^ 2) 1 4 q11EdgeS001G029082P08AtanH2 q11EdgeS001G029082P08AtanH1 q11EdgeS001G029082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58669b336749cb3b : q11EdgeS001G029082P08AtanH0 = N3.frac (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanH0_exact : hsum (-q11EdgeS001G029082P08AtanDown ^ 2) 0 6 = q11EdgeS001G029082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge8 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (-3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P08AtanH0 = N3.frac (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58669b336749cb3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P08AtanH1 = N3.frac (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e9d5ea06921c4f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3397554761382782510041 : Int) * (1367498482410760699904991093451656898111222212300706465806167228834751031068537085027114305475469 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4646150980098409275168344006717103258491449360880563846978004577948527678287730321818661422367960322050827453771684229 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH1) = N3.frac (-4646150980098409275168344006717103258491449360880563846978004577948527678287730321818661422367960322050827453771684229) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4646150980098409275168344006717103258491449360880563846978004577948527678287730321818661422367960322050827453771684229 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH1)) = N3.frac (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P08AtanDown ^ 2)) * q11EdgeS001G029082P08AtanH1)) = q11EdgeS001G029082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P08AtanDown ^ 2) 0 5 q11EdgeS001G029082P08AtanH1 q11EdgeS001G029082P08AtanH0 q11EdgeS001G029082P08AtanH1_exact hBridge33
theorem q11EdgeS001G029082P08AtanP0_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c50bde80cc2f3fbf : q11EdgeS001G029082P08AtanP1 = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanP1_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP1 = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c50bde80cc2f3fbf
  have hBridge2 : q11EdgeS001G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge10 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3397554761382782510041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08AtanP0 * (q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3397554761382782510041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3397554761382782510041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P08AtanP0 * (q11EdgeS001G029082P08AtanDown ^ 2)) = q11EdgeS001G029082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08AtanDown ^ 2) 0 q11EdgeS001G029082P08AtanP0 q11EdgeS001G029082P08AtanP1 q11EdgeS001G029082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab7a89b6de0d23b1 : q11EdgeS001G029082P08AtanP2 = N3.frac (11543378356594816199981182160395288265821681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanP2_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP2 = N3.frac (11543378356594816199981182160395288265821681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab7a89b6de0d23b1
  have hBridge2 : q11EdgeS001G029082P08AtanP1 = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c50bde80cc2f3fbf
  have hBridge3 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge10 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3397554761382782510041 : Int) * (3397554761382782510041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11543378356594816199981182160395288265821681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08AtanP1 * (q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (11543378356594816199981182160395288265821681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11543378356594816199981182160395288265821681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11543378356594816199981182160395288265821681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P08AtanP1 * (q11EdgeS001G029082P08AtanDown ^ 2)) = q11EdgeS001G029082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08AtanDown ^ 2) 1 q11EdgeS001G029082P08AtanP1 q11EdgeS001G029082P08AtanP2 q11EdgeS001G029082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24fcc39a7d5c4415 : q11EdgeS001G029082P08AtanP3 = N3.frac (39219260097891676869856310870097123613832445361714218084497998921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanP3_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP3 = N3.frac (39219260097891676869856310870097123613832445361714218084497998921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_24fcc39a7d5c4415
  have hBridge2 : q11EdgeS001G029082P08AtanP2 = N3.frac (11543378356594816199981182160395288265821681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab7a89b6de0d23b1
  have hBridge3 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge10 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11543378356594816199981182160395288265821681 : Int) * (3397554761382782510041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (39219260097891676869856310870097123613832445361714218084497998921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08AtanP2 * (q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (39219260097891676869856310870097123613832445361714218084497998921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39219260097891676869856310870097123613832445361714218084497998921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (39219260097891676869856310870097123613832445361714218084497998921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P08AtanP2 * (q11EdgeS001G029082P08AtanDown ^ 2)) = q11EdgeS001G029082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08AtanDown ^ 2) 2 q11EdgeS001G029082P08AtanP2 q11EdgeS001G029082P08AtanP3 q11EdgeS001G029082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28b4867a315fc39e : q11EdgeS001G029082P08AtanP4 = N3.frac (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanP4_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP4 = N3.frac (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28b4867a315fc39e
  have hBridge2 : q11EdgeS001G029082P08AtanP3 = N3.frac (39219260097891676869856310870097123613832445361714218084497998921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_24fcc39a7d5c4415
  have hBridge3 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge10 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39219260097891676869856310870097123613832445361714218084497998921 : Int) * (3397554761382782510041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08AtanP3 * (q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P08AtanP3 * (q11EdgeS001G029082P08AtanDown ^ 2)) = q11EdgeS001G029082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08AtanDown ^ 2) 3 q11EdgeS001G029082P08AtanP3 q11EdgeS001G029082P08AtanP4 q11EdgeS001G029082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be12284492a4f011 : q11EdgeS001G029082P08AtanP5 = N3.frac (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanP5_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP5 = N3.frac (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be12284492a4f011
  have hBridge2 : q11EdgeS001G029082P08AtanP4 = N3.frac (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28b4867a315fc39e
  have hBridge3 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge10 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133249583883501639633675697826960635632442119861321544997540433089918231939422089665761 : Int) * (3397554761382782510041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08AtanP4 * (q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P08AtanP4 * (q11EdgeS001G029082P08AtanDown ^ 2)) = q11EdgeS001G029082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08AtanDown ^ 2) 4 q11EdgeS001G029082P08AtanP4 q11EdgeS001G029082P08AtanP5 q11EdgeS001G029082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5bc5906f42cba5c2 : q11EdgeS001G029082P08AtanP6 = N3.frac (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanP6_exact : (q11EdgeS001G029082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P08AtanP6 = N3.frac (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5bc5906f42cba5c2
  have hBridge2 : q11EdgeS001G029082P08AtanP5 = N3.frac (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be12284492a4f011
  have hBridge3 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58288547429 : Int) * (58288547429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3397554761382782510041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P08AtanDown ^ 2) = (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanDown) := pow_two q11EdgeS001G029082P08AtanDown
  have hBridge10 : (q11EdgeS001G029082P08AtanDown ^ 2) = N3.frac (3397554761382782510041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452722758175665475269546701229304893117776211781252693089436871560204284176030898605695987179342362316406201 : Int) * (3397554761382782510041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P08AtanP5 * (q11EdgeS001G029082P08AtanDown ^ 2)) = N3.frac (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P08AtanP5 * (q11EdgeS001G029082P08AtanDown ^ 2)) = q11EdgeS001G029082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P08AtanDown ^ 2) 5 q11EdgeS001G029082P08AtanP5 q11EdgeS001G029082P08AtanP6 q11EdgeS001G029082P08AtanP5_exact hBridge19
def q11EdgeS001G029082P08AtanSeries : QI := ⟨((284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Rat) / (6435 * 2 ^ 507)), ((284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G029082P08AtanShifted : QI := ⟨((284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Rat) / (6435 * 2 ^ 507)), ((284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G029082P08AtanPositive : QI := ⟨((75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353 : Rat) / (122737884521484375 * 2 ^ 507)), ((75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G029082P08AtanValue : QI := ⟨((201370705587 : Rat) / 137438953472), ((805482822349 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f850d7ceea4ae75d : q11EdgeS001G029082P08AtanSeries.lo = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e90436f363edf20 : q11EdgeS001G029082P08AtanSeries.hi = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanSeries_exact : atser q11EdgeS001G029082P08AtanRatio = q11EdgeS001G029082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P08AtanRatio q11EdgeS001G029082P08AtanDown q11EdgeS001G029082P08AtanUp q11EdgeS001G029082P08AtanH0 q11EdgeS001G029082P08AtanP6 q11EdgeS001G029082P08AtanSeries
    q11EdgeS001G029082P08AtanDown_exact q11EdgeS001G029082P08AtanUp_exact q11EdgeS001G029082P08AtanH0_exact q11EdgeS001G029082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08AtanDown = N3.frac (58288547429) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082P08AtanUp = N3.frac (116577094859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P08AtanH0 = N3.frac (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58669b336749cb3b
  have hBridge7 : q11EdgeS001G029082P08AtanP6 = N3.frac (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5bc5906f42cba5c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58288547429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58288547429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (58288547429 : Int) * (1243609405321678692169831646365832582086434690727464786593623930468555938042743901847785293532386167178703147279148246651 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (72488185805243153450439922842139987946018684247978777726289811820105820987744063352155153820671178053139361518892204877639003910279 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanH0) = N3.frac (72488185805243153450439922842139987946018684247978777726289811820105820987744063352155153820671178053139361518892204877639003910279) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58288547429 : Int) * (1538150362626078263572542037702691689677721529363244982531836343266383224433900265384513427816830681049362901688629377653317164241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) = N3.frac (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) / (13 : Rat)) = N3.frac (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((72488185805243153450439922842139987946018684247978777726289811820105820987744063352155153820671178053139361518892204877639003910279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanH0) - ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) / (13 : Rat))) = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((72488185805243153450439922842139987946018684247978777726289811820105820987744063352155153820671178053139361518892204877639003910279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (89656550364863711858514079546729650754744021088943921333653219196948503358705347294320897859388703076808160985310737669348130247041311286389 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (284806728170232979681511585806328584293665431963399585902830617641040657837953514316969886653004630013440125520296866049356183354604190327845283039983107643 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanH0) + ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) / (13 : Rat))) = N3.frac (284806728170232979681511585806328584293665431963399585902830617641040657837953514316969886653004630013440125520296866049356183354604190327845283039983107643) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116577094859 : Int) * 549755813888 - (58288547429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G029082P08AtanUp - q11EdgeS001G029082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((284806728170232979681511585806328584293665431963399585902830617641040657837953514316969886653004630013440125520296866049356183354604190327845283039983107643 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanH0) + ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P08AtanUp - q11EdgeS001G029082P08AtanDown)) = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P08AtanSeries.lo = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f850d7ceea4ae75d
  have hBridge52 : q11EdgeS001G029082P08AtanSeries.hi = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e90436f363edf20
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanH0) - ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) / (13 : Rat))) = q11EdgeS001G029082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanH0) + ((q11EdgeS001G029082P08AtanDown * q11EdgeS001G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P08AtanUp - q11EdgeS001G029082P08AtanDown)) = q11EdgeS001G029082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e3d34977b243f47c : q11EdgeS001G029082P08AtanShifted.lo = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2912d5eee5fbdf6 : q11EdgeS001G029082P08AtanShifted.hi = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanShifted_exact : atanS q11EdgeS001G029082P08AtanReduced = q11EdgeS001G029082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P08AtanReduced q11EdgeS001G029082P08AtanRatio q11EdgeS001G029082P08AtanIndex q11EdgeS001G029082P08AtanSeries q11EdgeS001G029082P08AtanShifted
    q11EdgeS001G029082P08AtanIndex_exact q11EdgeS001G029082P08AtanRatio_exact q11EdgeS001G029082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08AtanSeries.lo = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f850d7ceea4ae75d
  have hBridge5 : q11EdgeS001G029082P08AtanSeries.hi = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e90436f363edf20
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P08AtanSeries.lo) = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P08AtanSeries.hi) = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P08AtanShifted.lo = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3d34977b243f47c
  have hBridge17 : q11EdgeS001G029082P08AtanShifted.hi = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2912d5eee5fbdf6
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P08AtanSeries.lo) = q11EdgeS001G029082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P08AtanSeries.hi) = q11EdgeS001G029082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cfb27247bf7ea33d : q11EdgeS001G029082P08AtanPositive.lo = N3.frac (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcc170756b105cd4 : q11EdgeS001G029082P08AtanPositive.hi = N3.frac (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P08AtanPositive_exact : atanP q11EdgeS001G029082P08AtanMagnitude = q11EdgeS001G029082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P08AtanMagnitude q11EdgeS001G029082P08AtanReduced q11EdgeS001G029082P08AtanShifted q11EdgeS001G029082P08AtanPositive
    q11EdgeS001G029082P08AtanReduced_exact q11EdgeS001G029082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08AtanMagnitude = N3.frac (2057881725032065177) (218189482500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218189482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218189482499999999 rfl
  have hInt7 : (1 : Int) * 218189482500000000 < (2057881725032065177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839692242532065176 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P08AtanShifted.lo = N3.frac (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3d34977b243f47c
  have hBridge24 : q11EdgeS001G029082P08AtanShifted.hi = N3.frac (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2912d5eee5fbdf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (284806728172685183285183877067185588465261992654011430269047547494040984380335016653310852444688488628334360241294606076427258991607633653467380222105419323 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P08AtanShifted.hi) = N3.frac (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (284806728170144219696650370731588655354914169609152389321952563158920341150948535298644768359183252324559330704250825969980725724311535678900712141809582533 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P08AtanShifted.lo) = N3.frac (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P08AtanPositive.lo = N3.frac (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfb27247bf7ea33d
  have hBridge46 : q11EdgeS001G029082P08AtanPositive.hi = N3.frac (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcc170756b105cd4
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P08AtanShifted.hi) = q11EdgeS001G029082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P08AtanShifted.lo) = q11EdgeS001G029082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P08AtanValue_exact : atanI q11EdgeS001G029082P08AtanArgument = q11EdgeS001G029082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P08AtanArgument q11EdgeS001G029082P08AtanMagnitude q11EdgeS001G029082P08AtanPositive q11EdgeS001G029082P08AtanValue
    q11EdgeS001G029082P08AtanMagnitude_exact q11EdgeS001G029082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08AtanArgument = N3.frac (2057881725032065177) (218189482500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218189482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218189482499999999 rfl
  have hInt7 : (0 : Int) * 218189482500000000 ≤ (2057881725032065177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2057881725032065177 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P08AtanPositive.lo = N3.frac (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfb27247bf7ea33d
  have hBridge10 : q11EdgeS001G029082P08AtanPositive.hi = N3.frac (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcc170756b105cd4
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1610965644696 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30347701632719645887414998178528379545493796818358146986374684600303450741289683998303212295840358094851576555180589934716726521897273145338283860683495106028751896444928 rfl
  have hInt13 : (75348200975746808153885739746631652029889897082886793905566157056761232285347183769132994640740085028252208752191243085343776656143198412614062626914676102890724992090353 : Int) * 1099511627776 < ((1610965644696 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21078735285765883735472881946192324908886309544647521764418723489781073135331606921310662323586383241246948377341014208213725250253050351483417982670104893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P08AtanPositive.lo) = N3.frac (1610965644696) 1099511627776 := root129_rdn_cert (1610965644696 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1610965644698 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32209133713156141886443943217943855542204063118198307520352438388663691426772679264593177776373220436458771392789558425898487002732152581582659434327743887170034410192895 rfl
  have hInt17 : (75348200975795273188409029202334555849695235818319873153910273323727945261009309709933341044102707250973428560488949380114146090255881544232772733376285203094254888025871 : Int) * 1099511627776 ≤ (1610965644698 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19217303205329387736443936906776848912176043244807361230440969701420832449848611655020696843053520899639753539732045717031964769418170915239042409025856112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G029082P08AtanPositive.hi) = N3.frac (1610965644698) 1099511627776 := root129_rup_cert (1610965644698 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P08AtanValue.lo = N3.frac (201370705587) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G029082P08AtanValue.hi = N3.frac (805482822349) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610965644696 : Int) * 137438953472 = (201370705587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P08AtanPositive.lo) = q11EdgeS001G029082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610965644698 : Int) * 549755813888 = (805482822349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P08AtanPositive.hi) = q11EdgeS001G029082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P08 : EV := ⟨⟨((-884508415261 : Rat) / 1099511627776), ((-221127103301 : Rat) / 274877906944)⟩, ⟨((39748784287 : Rat) / 274877906944), ((317990277875 : Rat) / 2199023255552)⟩, ⟨((201370705587 : Rat) / 137438953472), ((805482822349 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082P08AtU_exact : edge q11EdgeS001G029082P08U q11EdgeS001G029082Y = q11EdgeS001G029082P08 := by
  refine q11Edge082_exact q11EdgeS001G029082P08U q11EdgeS001G029082Y q11EdgeS001G029082P08LogArgument q11EdgeS001G029082P08AtanArgument q11EdgeS001G029082P08LogValue q11EdgeS001G029082P08AtanValue q11EdgeS001G029082P08
    q11EdgeS001G029082P08LogArgument_exact q11EdgeS001G029082P08AtanArgument_exact q11EdgeS001G029082P08LogValue_exact q11EdgeS001G029082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P08U = N3.frac (14405172075224456239) (12535586291083805000) := rfl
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
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (14405172075224456239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14405172075224456239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P08LogValue.lo = N3.frac (39748784287) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G029082P08LogValue.hi = N3.frac (317990277875) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39748784287 : Int) * (274877906944 : Int) = (39748784287 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) = N3.frac (39748784287) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317990277875 : Int) * (2199023255552 : Int) = (317990277875 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) = N3.frac (317990277875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P08AtanValue.lo = N3.frac (201370705587) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G029082P08AtanValue.hi = N3.frac (805482822349) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39748784287 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235129122657 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235129122657) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3445755722009016247695441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14405172075224456239 : Int) * (-235129122657 : Int) * (3445755722009016247695441920000 : Int) = (-3387075471770642401825959907023 : Int) * 12535586291083805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) - (1 : Rat))) = N3.frac (-3387075471770642401825959907023) (3445755722009016247695441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10767986631278175774048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (201370705587 : Int) * (10767986631278175774048256 : Int) = (1922242439367573256828125 : Int) * 2507117258216761 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.lo) = N3.frac (1922242439367573256828125) (10767986631278175774048256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3445755722009016247695441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10767986631278175774048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3445755722009016247695441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3387075471770642401825959907023 : Int) * 10767986631278175774048256 + (1922242439367573256828125 : Int) * 3445755722009016247695441920000) * (3445755722009016247695441920000 : Int) = (-2771957891173018959640959907023 : Int) * 3445755722009016247695441920000 * 10767986631278175774048256 := rfl
  have hBridge57 : ((q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.lo)) = N3.frac (-2771957891173018959640959907023) (3445755722009016247695441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317990277875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881032977677 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881032977677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14405172075224456239 : Int) * (-1881032977677 : Int) * (27566045776072129981563535360000 : Int) = (-27096603722609028357379350376803 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) - (1 : Rat))) = N3.frac (-27096603722609028357379350376803) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (426454916090224783130624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (805482822349 : Int) * (426454916090224783130624 : Int) = (76128413440394443734375 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.hi) = N3.frac (76128413440394443734375) (426454916090224783130624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (426454916090224783130624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-27096603722609028357379350376803 : Int) * 426454916090224783130624 + (76128413440394443734375 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-22175663077821931514389350376803 : Int) * 27566045776072129981563535360000 * 426454916090224783130624 := rfl
  have hBridge77 : ((q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.hi)) = N3.frac (-22175663077821931514389350376803) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3445755722009016247695441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-884508415261 : Int) * 3445755722009016247695441920000 ≤ (-2771957891173018959640959907023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543482035754100138254796849152 rfl
  have hInt80 : (-2771957891173018959640959907023 : Int) * 1099511627776 < ((-884508415261 : Int)+1) * 3445755722009016247695441920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2902273686254916109440645070847 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.lo))) = N3.frac (-884508415261) 1099511627776 := root129_rdn_cert (-884508415261 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-884508413204 : Int)-1) * 27566045776072129981563535360000 < (-22175663077821931514389350376803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21818363558641166725642947919871 rfl
  have hInt84 : (-22175663077821931514389350376803 : Int) * 1099511627776 ≤ (-884508413204 : Int) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5747682217430963255920587440128 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.hi))) = N3.frac (-884508413204) 1099511627776 := root129_rup_cert (-884508413204 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P08.g.lo = N3.frac (-884508415261) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-884508415261 : Int) * 1099511627776 = (-884508415261 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.lo))) = q11EdgeS001G029082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P08.g.hi = N3.frac (-221127103301) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-884508413204 : Int) * 274877906944 = (-221127103301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P08AtanValue.hi))) = q11EdgeS001G029082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P08.l.lo = N3.frac (39748784287) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39748784287 : Int) * 274877906944 = (39748784287 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.lo) = q11EdgeS001G029082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P08.l.hi = N3.frac (317990277875) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317990277875 : Int) * 2199023255552 = (317990277875 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P08LogValue.hi) = q11EdgeS001G029082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P08.a.lo = N3.frac (201370705587) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201370705587 : Int) * 137438953472 = (201370705587 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G029082P08AtanValue.lo = q11EdgeS001G029082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P08.a.hi = N3.frac (805482822349) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805482822349 : Int) * 549755813888 = (805482822349 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082P08AtanValue.hi = q11EdgeS001G029082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P08_exact : edge (q11EdgeS001G029082X - pinnedEdge 8) q11EdgeS001G029082Y = q11EdgeS001G029082P08 := by
  rw [q11EdgeS001G029082P08U_exact]
  exact q11EdgeS001G029082P08AtU_exact

end Li2Lean.P0.Q11Data
end
