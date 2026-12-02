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
def q11EdgeS000G008082P00U : Rat := ((10781914949448618078879 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082P00LogArgument : Rat := ((116255262360907988504218060705039084665896641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082P00AtanArgument : Rat := ((10781914949448618078879 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082P00U_exact : q11EdgeS000G008082X - pinnedEdge 0 = q11EdgeS000G008082P00U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (8 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (10781914949448618078879 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 0) = N3.frac (10781914949448618078879) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P00U = N3.frac (10781914949448618078879) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781914949448618078879 : Int) * 5000212520118395605000 = (10781914949448618078879 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 0) = q11EdgeS000G008082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P00LogArgument_exact : q11EdgeS000G008082P00U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P00LogArgument := by
  have hBridge1 : q11EdgeS000G008082P00U = N3.frac (10781914949448618078879) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781914949448618078879 : Int) * (10781914949448618078879 : Int) * (25002125246348756772881966719283316025000000 : Int) = (116249689977143596543315560705039084665896641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082P00U * q11EdgeS000G008082P00U) = N3.frac (116249689977143596543315560705039084665896641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00U ^ 2) = (q11EdgeS000G008082P00U * q11EdgeS000G008082P00U) := pow_two q11EdgeS000G008082P00U
  have hBridge8 : (q11EdgeS000G008082P00U ^ 2) = N3.frac (116249689977143596543315560705039084665896641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116249689977143596543315560705039084665896641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (116255262360907988504218060705039084665896641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P00U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (116255262360907988504218060705039084665896641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P00LogArgument = N3.frac (116255262360907988504218060705039084665896641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116255262360907988504218060705039084665896641 : Int) * 25002125246348756772881966719283316025000000 = (116255262360907988504218060705039084665896641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P00U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P00AtanArgument_exact : q11EdgeS000G008082P00U / q11EdgeS000G008082Y = q11EdgeS000G008082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P00U = N3.frac (10781914949448618078879) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781914949448618078879 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (10781914949448618078879 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P00U / q11EdgeS000G008082Y) = N3.frac (10781914949448618078879) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P00AtanArgument = N3.frac (10781914949448618078879) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781914949448618078879 : Int) * 74648400950000000000 = (10781914949448618078879 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P00U / q11EdgeS000G008082Y) = q11EdgeS000G008082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P00LogK : Int := 2
def q11EdgeS000G008082P00LogDown : Rat := ((1278131473789 : Rat) / 1099511627776)
def q11EdgeS000G008082P00LogUp : Rat := ((639065736895 : Rat) / 549755813888)
def q11EdgeS000G008082P00LogY : Rat := ((178619846013 : Rat) / 2377643101565)
theorem q11EdgeS000G008082P00LogK_exact : logRed q11EdgeS000G008082P00LogArgument = q11EdgeS000G008082P00LogK := by
  have hBridge1 : q11EdgeS000G008082P00LogArgument = N3.frac (116255262360907988504218060705039084665896641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5683324949424068194092750185534371392208961 : Int) * 116255262360907988504218060705039084665896641 + (-26426410817779517604730542295791912850907068 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P00LogArgument.num = (116255262360907988504218060705039084665896641 : Int) ∧ q11EdgeS000G008082P00LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (5683324949424068194092750185534371392208961) (-26426410817779517604730542295791912850907068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116255262360907988504218060705039084665896641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116255262360907988504218060705039084665896641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116255262360907988504218060705039084665896641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116255262360907988504218060705039084665896641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (116255262360907988504218060705039084665896641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P00LogArgument / pow2z (2 : Int)) = N3.frac (116255262360907988504218060705039084665896641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100008500985395027091527866877133264100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100008500985395027091527866877133264099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116255262360907988504218060705039084665896641 : Int) * 3 ≤ (4 : Int) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51268216858856142853457285393415802402310077 rfl
  have hBridge42 : (q11EdgeS000G008082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100008500985395027091527866877133264100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100008500985395027091527866877133264099999999 rfl
  have hInt45 : (2 : Int) * 100008500985395027091527866877133264100000000 ≤ (116255262360907988504218060705039084665896641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148748785111933911329598448360850725797689923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116255262360907988504218060705039084665896641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G008082P00LogDown_exact : rdn (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK) = q11EdgeS000G008082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogArgument = N3.frac (116255262360907988504218060705039084665896641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116255262360907988504218060705039084665896641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (116255262360907988504218060705039084665896641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK) = N3.frac (116255262360907988504218060705039084665896641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100008500985395027091527866877133264100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278131473789 : Int) * 100008500985395027091527866877133264100000000 ≤ (116255262360907988504218060705039084665896641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76282488788600680421770359211932185580700416 rfl
  have hInt18 : (116255262360907988504218060705039084665896641 : Int) * 1099511627776 < ((1278131473789 : Int)+1) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23726012196794346669757507665201078519299583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK)) = N3.frac (1278131473789) 1099511627776 := root129_rdn_cert (1278131473789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P00LogDown = N3.frac (1278131473789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278131473789 : Int) * 1099511627776 = (1278131473789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK)) = q11EdgeS000G008082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P00LogUp_exact : rup (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK) = q11EdgeS000G008082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogArgument = N3.frac (116255262360907988504218060705039084665896641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116255262360907988504218060705039084665896641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (116255262360907988504218060705039084665896641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK) = N3.frac (116255262360907988504218060705039084665896641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100008500985395027091527866877133264100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278131473790 : Int)-1) * 100008500985395027091527866877133264100000000 < (116255262360907988504218060705039084665896641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76282488788600680421770359211932185580700415 rfl
  have hInt18 : (116255262360907988504218060705039084665896641 : Int) * 1099511627776 ≤ (1278131473790 : Int) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23726012196794346669757507665201078519299584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK)) = N3.frac (1278131473790) 1099511627776 := root129_rup_cert (1278131473790 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P00LogUp = N3.frac (639065736895) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278131473790 : Int) * 549755813888 = (639065736895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P00LogArgument / pow2z q11EdgeS000G008082P00LogK)) = q11EdgeS000G008082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P00LogY_exact : logCoordinate q11EdgeS000G008082P00LogDown = q11EdgeS000G008082P00LogY := by
  have hBridge1 : q11EdgeS000G008082P00LogDown = N3.frac (1278131473789) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278131473789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178619846013 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P00LogDown - (1 : Rat)) = N3.frac (178619846013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278131473789 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377643101565 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P00LogDown + (1 : Rat)) = N3.frac (2377643101565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178619846013 : Int) * 1099511627776 * (2377643101565 : Int) = (178619846013 : Int) * 1099511627776 * (2377643101565 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P00LogDown - (1 : Rat)) / (q11EdgeS000G008082P00LogDown + (1 : Rat))) = N3.frac (178619846013) (2377643101565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P00LogDown = ((q11EdgeS000G008082P00LogDown - (1 : Rat)) / (q11EdgeS000G008082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P00LogDown = N3.frac (178619846013) (2377643101565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt23 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178619846013 : Int) * 2377643101565 = (178619846013 : Int) * 2377643101565 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P00LogDown = q11EdgeS000G008082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P00LogH0 : Rat := ((63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124 : Rat) / 63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875)
def q11EdgeS000G008082P00LogH1 : Rat := ((11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963 : Rat) / 33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625)
def q11EdgeS000G008082P00LogH2 : Rat := ((399077813049776511037043464428240446965169608615670175809585236893044087584 : Rat) / 1987342293406998257323167084004564147127021768919749972410090940142285921875)
def q11EdgeS000G008082P00LogH3 : Rat := ((353093970833097016794600883793139378077388826561127 : Rat) / 2460806045645342615159840590083460082069827088748125)
def q11EdgeS000G008082P00LogH4 : Rat := ((62472199347123332447906996 : Rat) / 559665485123543657639473275)
def q11EdgeS000G008082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P00LogP1 : Rat := ((31905049389707831996169 : Rat) / 5653186718419632905449225)
def q11EdgeS000G008082P00LogP2 : Rat := ((1017932176559696102915273833716282591230676561 : Rat) / 31958520073316137859218708962122858208699053100625)
def q11EdgeS000G008082P00LogP3 : Rat := ((32477176368509897234841543190695897824694283652738584873521030094809 : Rat) / 180667481218818023393015189454960377011547433538159088400917358194753265625)
def q11EdgeS000G008082P00LogP4 : Rat := ((1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721 : Rat) / 1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625)
def q11EdgeS000G008082P00LogP5 : Rat := ((33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849 : Rat) / 5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625)
def q11EdgeS000G008082P00LogP6 : Rat := ((1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481 : Rat) / 32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625)
theorem q11EdgeS000G008082P00LogH6_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 6 0 = q11EdgeS000G008082P00LogH6 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P00LogH5_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 5 1 = q11EdgeS000G008082P00LogH5 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31905049389707831996169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5653186718419632905449225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH6)) = q11EdgeS000G008082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 5 0 q11EdgeS000G008082P00LogH6 q11EdgeS000G008082P00LogH5 q11EdgeS000G008082P00LogH6_exact hBridge32
theorem q11EdgeS000G008082P00LogH4_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 4 2 = q11EdgeS000G008082P00LogH4 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH4 = N3.frac (62472199347123332447906996) (559665485123543657639473275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62185053902615961959941475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31905049389707831996169 : Int) * (1 : Int) * (62185053902615961959941475 : Int) = (31905049389707831996169 : Int) * 5653186718419632905449225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH5) = N3.frac (31905049389707831996169) (62185053902615961959941475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62185053902615961959941475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559665485123543657639473275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62185053902615961959941475 + (31905049389707831996169 : Int) * 9) * (559665485123543657639473275 : Int) = (62472199347123332447906996 : Int) * 9 * 62185053902615961959941475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH5)) = N3.frac (62472199347123332447906996) (559665485123543657639473275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559665485123543657639473275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559665485123543657639473275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62472199347123332447906996 : Int) * 559665485123543657639473275 = (62472199347123332447906996 : Int) * 559665485123543657639473275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH5)) = q11EdgeS000G008082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 4 1 q11EdgeS000G008082P00LogH5 q11EdgeS000G008082P00LogH4 q11EdgeS000G008082P00LogH5_exact hBridge32
theorem q11EdgeS000G008082P00LogH3_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 3 3 = q11EdgeS000G008082P00LogH3 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH3 = N3.frac (353093970833097016794600883793139378077388826561127) (2460806045645342615159840590083460082069827088748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P00LogH4 = N3.frac (62472199347123332447906996) (559665485123543657639473275) := rfl
  have hInt19 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559665485123543657639473275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351543720806477516451405798583351440295689584106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31905049389707831996169 : Int) * (62472199347123332447906996 : Int) * (351543720806477516451405798583351440295689584106875 : Int) = (221464289517071477599297887112562540242748922036 : Int) * 5653186718419632905449225 * 559665485123543657639473275 := rfl
  have hBridge23 : ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH4) = N3.frac (221464289517071477599297887112562540242748922036) (351543720806477516451405798583351440295689584106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351543720806477516451405798583351440295689584106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2460806045645342615159840590083460082069827088748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351543720806477516451405798583351440295689584106875 + (221464289517071477599297887112562540242748922036 : Int) * 7) * (2460806045645342615159840590083460082069827088748125 : Int) = (353093970833097016794600883793139378077388826561127 : Int) * 7 * 351543720806477516451405798583351440295689584106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH4)) = N3.frac (353093970833097016794600883793139378077388826561127) (2460806045645342615159840590083460082069827088748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2460806045645342615159840590083460082069827088748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2460806045645342615159840590083460082069827088748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353093970833097016794600883793139378077388826561127 : Int) * 2460806045645342615159840590083460082069827088748125 = (353093970833097016794600883793139378077388826561127 : Int) * 2460806045645342615159840590083460082069827088748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH4)) = q11EdgeS000G008082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 3 2 q11EdgeS000G008082P00LogH4 q11EdgeS000G008082P00LogH3 q11EdgeS000G008082P00LogH4_exact hBridge32
theorem q11EdgeS000G008082P00LogH2_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 2 4 = q11EdgeS000G008082P00LogH2 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH2 = N3.frac (399077813049776511037043464428240446965169608615670175809585236893044087584) (1987342293406998257323167084004564147127021768919749972410090940142285921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P00LogH3 = N3.frac (353093970833097016794600883793139378077388826561127) (2460806045645342615159840590083460082069827088748125) := rfl
  have hInt19 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2460806045645342615159840590083460082069827088748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31905049389707831996169 : Int) * (353093970833097016794600883793139378077388826561127 : Int) * (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) = (1609354368376859572410047627327617539765254831720181327567048864586903209 : Int) * 5653186718419632905449225 * 2460806045645342615159840590083460082069827088748125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH3) = N3.frac (1609354368376859572410047627327617539765254831720181327567048864586903209) (1987342293406998257323167084004564147127021768919749972410090940142285921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1987342293406998257323167084004564147127021768919749972410090940142285921875 + (1609354368376859572410047627327617539765254831720181327567048864586903209 : Int) * 5) * (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) = (399077813049776511037043464428240446965169608615670175809585236893044087584 : Int) * 5 * 1987342293406998257323167084004564147127021768919749972410090940142285921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH3)) = N3.frac (399077813049776511037043464428240446965169608615670175809585236893044087584) (1987342293406998257323167084004564147127021768919749972410090940142285921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399077813049776511037043464428240446965169608615670175809585236893044087584 : Int) * 1987342293406998257323167084004564147127021768919749972410090940142285921875 = (399077813049776511037043464428240446965169608615670175809585236893044087584 : Int) * 1987342293406998257323167084004564147127021768919749972410090940142285921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH3)) = q11EdgeS000G008082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 2 3 q11EdgeS000G008082P00LogH3 q11EdgeS000G008082P00LogH2 q11EdgeS000G008082P00LogH3_exact hBridge32
theorem q11EdgeS000G008082P00LogH1_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 1 5 = q11EdgeS000G008082P00LogH1 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH1 = N3.frac (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963) (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P00LogH2 = N3.frac (399077813049776511037043464428240446965169608615670175809585236893044087584) (1987342293406998257323167084004564147127021768919749972410090940142285921875) := rfl
  have hInt19 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1987342293406998257323167084004564147127021768919749972410090940142285921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11234817058042055737252979260795609207324691342583705629792762298923594797584147313572427690129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31905049389707831996169 : Int) * (399077813049776511037043464428240446965169608615670175809585236893044087584 : Int) * (11234817058042055737252979260795609207324691342583705629792762298923594797584147313572427690129296875 : Int) = (12732597335689708345086757646689354842521428305476417660621212323954854418795917826241505988465696 : Int) * 5653186718419632905449225 * 1987342293406998257323167084004564147127021768919749972410090940142285921875 := rfl
  have hBridge23 : ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH2) = N3.frac (12732597335689708345086757646689354842521428305476417660621212323954854418795917826241505988465696) (11234817058042055737252979260795609207324691342583705629792762298923594797584147313572427690129296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11234817058042055737252979260795609207324691342583705629792762298923594797584147313572427690129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11234817058042055737252979260795609207324691342583705629792762298923594797584147313572427690129296875 + (12732597335689708345086757646689354842521428305476417660621212323954854418795917826241505988465696 : Int) * 3) * (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 : Int) = (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963 : Int) * 3 * 11234817058042055737252979260795609207324691342583705629792762298923594797584147313572427690129296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH2)) = N3.frac (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963) (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963 : Int) * 33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 = (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963 : Int) * 33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH2)) = q11EdgeS000G008082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 1 4 q11EdgeS000G008082P00LogH2 q11EdgeS000G008082P00LogH1 q11EdgeS000G008082P00LogH2_exact hBridge32
theorem q11EdgeS000G008082P00LogH0_exact : hsum (q11EdgeS000G008082P00LogY ^ 2) 0 6 = q11EdgeS000G008082P00LogH0 := by
  have hBridge1 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt2 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge6 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge8 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P00LogH0 = N3.frac (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124) (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P00LogH1 = N3.frac (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963) (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625) := rfl
  have hInt19 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31905049389707831996169 : Int) * (11273014850049124862288239533735677271852255627500134882774625935895459360840535067051152208094693963 : Int) * (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) = (119888698520575719470562386045561375616009313855797778738648283335378697046002268899113470198272825935414085971669147809249 : Int) * 5653186718419632905449225 * 33704451174126167211758937782386827621974074027751116889378286896770784392752441940717283070387890625 := rfl
  have hBridge23 : ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH1) = N3.frac (119888698520575719470562386045561375616009313855797778738648283335378697046002268899113470198272825935414085971669147809249) (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 + (119888698520575719470562386045561375616009313855797778738648283335378697046002268899113470198272825935414085971669147809249 : Int) * 1) * (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) = (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124 : Int) * 1 * 63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH1)) = N3.frac (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124) (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124 : Int) * 63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 = (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124 : Int) * 63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P00LogY ^ 2) * q11EdgeS000G008082P00LogH1)) = q11EdgeS000G008082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 0 5 q11EdgeS000G008082P00LogH1 q11EdgeS000G008082P00LogH0 q11EdgeS000G008082P00LogH1_exact hBridge32
theorem q11EdgeS000G008082P00LogP0_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P00LogP0 := by
  have hBridge1 : q11EdgeS000G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P00LogP1_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P00LogP1 := by
  have hBridge1 : q11EdgeS000G008082P00LogP1 = N3.frac (31905049389707831996169) (5653186718419632905449225) := rfl
  have hBridge2 : q11EdgeS000G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt4 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge8 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge10 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31905049389707831996169 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 1 * 5653186718419632905449225 := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogP0 * (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31905049389707831996169 : Int) * 5653186718419632905449225 = (31905049389707831996169 : Int) * 5653186718419632905449225 := rfl
  have hBridge19 : (q11EdgeS000G008082P00LogP0 * (q11EdgeS000G008082P00LogY ^ 2)) = q11EdgeS000G008082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 0 q11EdgeS000G008082P00LogP0 q11EdgeS000G008082P00LogP1 q11EdgeS000G008082P00LogP0_exact hBridge19
theorem q11EdgeS000G008082P00LogP2_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P00LogP2 := by
  have hBridge1 : q11EdgeS000G008082P00LogP2 = N3.frac (1017932176559696102915273833716282591230676561) (31958520073316137859218708962122858208699053100625) := rfl
  have hBridge2 : q11EdgeS000G008082P00LogP1 = N3.frac (31905049389707831996169) (5653186718419632905449225) := rfl
  have hBridge3 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt4 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge8 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge10 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge9.trans hBridge8
  have hInt11 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31958520073316137859218708962122858208699053100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31905049389707831996169 : Int) * (31905049389707831996169 : Int) * (31958520073316137859218708962122858208699053100625 : Int) = (1017932176559696102915273833716282591230676561 : Int) * 5653186718419632905449225 * 5653186718419632905449225 := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogP1 * (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (1017932176559696102915273833716282591230676561) (31958520073316137859218708962122858208699053100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31958520073316137859218708962122858208699053100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31958520073316137859218708962122858208699053100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017932176559696102915273833716282591230676561 : Int) * 31958520073316137859218708962122858208699053100625 = (1017932176559696102915273833716282591230676561 : Int) * 31958520073316137859218708962122858208699053100625 := rfl
  have hBridge19 : (q11EdgeS000G008082P00LogP1 * (q11EdgeS000G008082P00LogY ^ 2)) = q11EdgeS000G008082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 1 q11EdgeS000G008082P00LogP1 q11EdgeS000G008082P00LogP2 q11EdgeS000G008082P00LogP1_exact hBridge19
theorem q11EdgeS000G008082P00LogP3_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P00LogP3 := by
  have hBridge1 : q11EdgeS000G008082P00LogP3 = N3.frac (32477176368509897234841543190695897824694283652738584873521030094809) (180667481218818023393015189454960377011547433538159088400917358194753265625) := rfl
  have hBridge2 : q11EdgeS000G008082P00LogP2 = N3.frac (1017932176559696102915273833716282591230676561) (31958520073316137859218708962122858208699053100625) := rfl
  have hBridge3 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt4 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge8 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge10 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge9.trans hBridge8
  have hInt11 : (31958520073316137859218708962122858208699053100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180667481218818023393015189454960377011547433538159088400917358194753265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1017932176559696102915273833716282591230676561 : Int) * (31905049389707831996169 : Int) * (180667481218818023393015189454960377011547433538159088400917358194753265625 : Int) = (32477176368509897234841543190695897824694283652738584873521030094809 : Int) * 31958520073316137859218708962122858208699053100625 * 5653186718419632905449225 := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogP2 * (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (32477176368509897234841543190695897824694283652738584873521030094809) (180667481218818023393015189454960377011547433538159088400917358194753265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180667481218818023393015189454960377011547433538159088400917358194753265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180667481218818023393015189454960377011547433538159088400917358194753265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32477176368509897234841543190695897824694283652738584873521030094809 : Int) * 180667481218818023393015189454960377011547433538159088400917358194753265625 = (32477176368509897234841543190695897824694283652738584873521030094809 : Int) * 180667481218818023393015189454960377011547433538159088400917358194753265625 := rfl
  have hBridge19 : (q11EdgeS000G008082P00LogP2 * (q11EdgeS000G008082P00LogY ^ 2)) = q11EdgeS000G008082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 2 q11EdgeS000G008082P00LogP2 q11EdgeS000G008082P00LogP3 q11EdgeS000G008082P00LogP2_exact hBridge19
theorem q11EdgeS000G008082P00LogP4_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P00LogP4 := by
  have hBridge1 : q11EdgeS000G008082P00LogP4 = N3.frac (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721) (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625) := rfl
  have hBridge2 : q11EdgeS000G008082P00LogP3 = N3.frac (32477176368509897234841543190695897824694283652738584873521030094809) (180667481218818023393015189454960377011547433538159088400917358194753265625) := rfl
  have hBridge3 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt4 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge8 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge10 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge9.trans hBridge8
  have hInt11 : (180667481218818023393015189454960377011547433538159088400917358194753265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32477176368509897234841543190695897824694283652738584873521030094809 : Int) * (31905049389707831996169 : Int) * (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 : Int) = (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721 : Int) * 180667481218818023393015189454960377011547433538159088400917358194753265625 * 5653186718419632905449225 := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogP3 * (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721) (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721 : Int) * 1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 = (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721 : Int) * 1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 := rfl
  have hBridge19 : (q11EdgeS000G008082P00LogP3 * (q11EdgeS000G008082P00LogY ^ 2)) = q11EdgeS000G008082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 3 q11EdgeS000G008082P00LogP3 q11EdgeS000G008082P00LogP4 q11EdgeS000G008082P00LogP3_exact hBridge19
theorem q11EdgeS000G008082P00LogP5_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P00LogP5 := by
  have hBridge1 : q11EdgeS000G008082P00LogP5 = N3.frac (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849) (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625) := rfl
  have hBridge2 : q11EdgeS000G008082P00LogP4 = N3.frac (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721) (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625) := rfl
  have hBridge3 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt4 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge8 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge10 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge9.trans hBridge8
  have hInt11 : (1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036185916075560320191789001999900208269647490552092895115738240839589116645310777794786721 : Int) * (31905049389707831996169 : Int) * (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 : Int) = (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849 : Int) * 1021347005276550521568452660072328109756790122053064148162978390811235890689467937597493426375390625 * 5653186718419632905449225 := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogP4 * (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849) (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849 : Int) * 5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 = (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849 : Int) * 5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 := rfl
  have hBridge19 : (q11EdgeS000G008082P00LogP4 * (q11EdgeS000G008082P00LogY ^ 2)) = q11EdgeS000G008082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 4 q11EdgeS000G008082P00LogP4 q11EdgeS000G008082P00LogP5 q11EdgeS000G008082P00LogP4_exact hBridge19
theorem q11EdgeS000G008082P00LogP6_exact : (q11EdgeS000G008082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P00LogP6 := by
  have hBridge1 : q11EdgeS000G008082P00LogP6 = N3.frac (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481) (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625) := rfl
  have hBridge2 : q11EdgeS000G008082P00LogP5 = N3.frac (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849) (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625) := rfl
  have hBridge3 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hInt4 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge8 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge10 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge9.trans hBridge8
  have hInt11 : (5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33059562829310406616945649829150358724123339113242738120635074927013562942337097203753492552826217353567044071849 : Int) * (31905049389707831996169 : Int) * (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 : Int) = (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481 : Int) * 5773865325127062136682812937923047543567848829335373411094859453479360759957458198375463994631040284807261522942000478515625 * 5653186718419632905449225 := rfl
  have hBridge15 : (q11EdgeS000G008082P00LogP5 * (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481) (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481 : Int) * 32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 = (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481 : Int) * 32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 := rfl
  have hBridge19 : (q11EdgeS000G008082P00LogP5 * (q11EdgeS000G008082P00LogY ^ 2)) = q11EdgeS000G008082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00LogY ^ 2) 5 q11EdgeS000G008082P00LogP5 q11EdgeS000G008082P00LogP6 q11EdgeS000G008082P00LogP5_exact hBridge19
def q11EdgeS000G008082P00LogPositive : QI := ⟨((1689759684095 : Rat) / 1099511627776), ((3300311883 : Rat) / 2147483648)⟩
theorem q11EdgeS000G008082P00LogPositive_exact : logPos q11EdgeS000G008082P00LogArgument q11EdgeS000G008082P00LogK = q11EdgeS000G008082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P00LogArgument q11EdgeS000G008082P00LogK q11EdgeS000G008082P00LogDown q11EdgeS000G008082P00LogUp q11EdgeS000G008082P00LogY q11EdgeS000G008082P00LogH0 q11EdgeS000G008082P00LogP6 q11EdgeS000G008082P00LogPositive
    q11EdgeS000G008082P00LogDown_exact q11EdgeS000G008082P00LogUp_exact q11EdgeS000G008082P00LogY_exact q11EdgeS000G008082P00LogH0_exact q11EdgeS000G008082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00LogDown = N3.frac (1278131473789) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P00LogUp = N3.frac (639065736895) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082P00LogY = N3.frac (178619846013) (2377643101565) := rfl
  have hBridge7 : q11EdgeS000G008082P00LogH0 = N3.frac (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124) (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875) := rfl
  have hBridge8 : q11EdgeS000G008082P00LogP6 = N3.frac (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481) (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278131473789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278131473788 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377643101565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377643101564 rfl
  have hInt15 : (0 : Int) * 2377643101565 ≤ (178619846013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178619846013 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G008082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178619846013 : Int) * (63632407274918259222981504703199084354862346436544905300782102271608347056578042451029217411139715958815290838333674411481124 : Int) * (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) = (11366010788882400419570973400832455715948109768307510260585366556221100453091431741319815907341674575392145899452970600891236768136158612 : Int) * 2377643101565 * 63512518576397683503510942317153522979246337122689107522043453988272968359532040182130103940941443132879876752362005263671875 := rfl
  have hBridge21 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0) = N3.frac (11366010788882400419570973400832455715948109768307510260585366556221100453091431741319815907341674575392145899452970600891236768136158612) (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11366010788882400419570973400832455715948109768307510260585366556221100453091431741319815907341674575392145899452970600891236768136158612 : Int) * (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) = (22732021577764800839141946801664911431896219536615020521170733112442200906182863482639631814683349150784291798905941201782473536272317224 : Int) * 1 * 151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) = N3.frac (22732021577764800839141946801664911431896219536615020521170733112442200906182863482639631814683349150784291798905941201782473536272317224) (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77608027366361528845789748127716658107350278052392183814467988580027418185380859100414898522234127653815940029088010709133721402923570463914852142173038330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178619846013 : Int) * (1054766984871297716275268620665139312460570532356543670783543427258655732563710137611860368634997978952677873547014838808210675528746481 : Int) * (77608027366361528845789748127716658107350278052392183814467988580027418185380859100414898522234127653815940029088010709133721402923570463914852142173038330078125 : Int) = (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * 2377643101565 * 32640738769951963215511581908757051224443859083029553236785932154601939358951233683329603929127671644550493682321996979403593470423271971601806640625 := rfl
  have hBridge31 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) = N3.frac (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253) (77608027366361528845789748127716658107350278052392183814467988580027418185380859100414898522234127653815940029088010709133721402923570463914852142173038330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377643101565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178619846013 : Int) * (178619846013 : Int) * (5653186718419632905449225 : Int) = (31905049389707831996169 : Int) * 2377643101565 * 2377643101565 := rfl
  have hBridge36 : (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) = N3.frac (31905049389707831996169) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G008082P00LogY ^ 2) = (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogY) := pow_two q11EdgeS000G008082P00LogY
  have hBridge38 : (q11EdgeS000G008082P00LogY ^ 2) = N3.frac (31905049389707831996169) (5653186718419632905449225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5653186718419632905449225 - (31905049389707831996169 : Int) * 1) * (5653186718419632905449225 : Int) = (5621281669029925073453056 : Int) * 1 * 5653186718419632905449225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2)) = N3.frac (5621281669029925073453056) (5653186718419632905449225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77608027366361528845789748127716658107350278052392183814467988580027418185380859100414898522234127653815940029088010709133721402923570463914852142173038330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5653186718419632905449225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77170028752571931565925644681529899993568347429237285165065789342775136421956638516591257654688857614857974753268179932956751148981789382677172217446400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5621281669029925073453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * 5653186718419632905449225 * (77170028752571931565925644681529899993568347429237285165065789342775136421956638516591257654688857614857974753268179932956751148981789382677172217446400000000000 : Int) = (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * 77608027366361528845789748127716658107350278052392183814467988580027418185380859100414898522234127653815940029088010709133721402923570463914852142173038330078125 * (5621281669029925073453056 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))) = N3.frac (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253) (77170028752571931565925644681529899993568347429237285165065789342775136421956638516591257654688857614857974753268179932956751148981789382677172217446400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77170028752571931565925644681529899993568347429237285165065789342775136421956638516591257654688857614857974753268179932956751148981789382677172217446400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * (38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 : Int) = (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * 1 * 77170028752571931565925644681529899993568347429237285165065789342775136421956638516591257654688857614857974753268179932956751148981789382677172217446400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2)))) = N3.frac (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253) (38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G008082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G008082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G008082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G008082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639065736895 : Int) * 1099511627776 - (1278131473789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G008082P00LogUp - q11EdgeS000G008082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278131473789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278131473789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278131473789 : Int) = (1 : Int) * 1099511627776 * (1278131473789 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G008082P00LogUp - q11EdgeS000G008082P00LogDown) / q11EdgeS000G008082P00LogDown) = N3.frac (1) (1278131473789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (424435158139145623612591045748414449964625910860805068407861841385263250320761511841251917100788716881718861142974989631262131319399841604724447195955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22732021577764800839141946801664911431896219536615020521170733112442200906182863482639631814683349150784291798905941201782473536272317224 : Int) * 38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 - (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * 151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375) * (424435158139145623612591045748414449964625910860805068407861841385263250320761511841251917100788716881718861142974989631262131319399841604724447195955200000000000 : Int) = (63891548097538922757497164045039119231009119219913490190924276218408552444282552661249841078044247943859691146201910423577812604540819640935889132186671660185489 : Int) * 151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 * 38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) = N3.frac (63891548097538922757497164045039119231009119219913490190924276218408552444282552661249841078044247943859691146201910423577812604540819640935889132186671660185489) (424435158139145623612591045748414449964625910860805068407861841385263250320761511841251917100788716881718861142974989631262131319399841604724447195955200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G008082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (424435158139145623612591045748414449964625910860805068407861841385263250320761511841251917100788716881718861142974989631262131319399841604724447195955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((63891548097538922757497164045039119231009119219913490190924276218408552444282552661249841078044247943859691146201910423577812604540819640935889132186671660185489 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 424435158139145623612591045748414449964625910860805068407861841385263250320761511841251917100788716881718861142974989631262131319399841604724447195955200000000000) * (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 : Int) = (6369957172723296366149115234962065225164367988293974045970461291843141446669332428140297339727385018749164831567229007397177369376397073810656261311070517785003066306057 : Int) * 424435158139145623612591045748414449964625910860805068407861841385263250320761511841251917100788716881718861142974989631262131319399841604724447195955200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogK : Rat) * L2.lo)) = N3.frac (6369957172723296366149115234962065225164367988293974045970461291843141446669332428140297339727385018749164831567229007397177369376397073810656261311070517785003066306057) (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22732021577764800839141946801664911431896219536615020521170733112442200906182863482639631814683349150784291798905941201782473536272317224 : Int) * 38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 + (188402316417307498704567044943418093628899800623651264488266294031439353671909614492197538608040754003093536786960076623748607303007403791135630253 : Int) * 151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375) * (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 : Int) = (12778309619508613521691668962002123941199574883594665197307599309245458860550248865406124617912615257941813608557995696277425145245308422059311059014015328810211 : Int) * 151010101656190866610168992457872710278641760122556127541953169547382709628206870050632027822495842436507580592060937634779652495458984375 * 38585014376285965782962822340764949996784173714618642582532894671387568210978319258295628827344428807428987376634089966478375574490894691338586108723200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) = N3.frac (12778309619508613521691668962002123941199574883594665197307599309245458860550248865406124617912615257941813608557995696277425145245308422059311059014015328810211) (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278131473789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12778309619508613521691668962002123941199574883594665197307599309245458860550248865406124617912615257941813608557995696277425145245308422059311059014015328810211 : Int) * 1278131473789 + (1 : Int) * 84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000) * (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 : Int) = (12778309619575028466764716023303840339652293879908536496587087874464489258622010975895623531293989867721298458361338443423561316189868980101857350357375328810211 : Int) * 84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 * 1278131473789 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogUp - q11EdgeS000G008082P00LogDown) / q11EdgeS000G008082P00LogDown)) = N3.frac (12778309619575028466764716023303840339652293879908536496587087874464489258622010975895623531293989867721298458361338443423561316189868980101857350357375328810211) (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G008082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12778309619575028466764716023303840339652293879908536496587087874464489258622010975895623531293989867721298458361338443423561316189868980101857350357375328810211 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000) * (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 : Int) = (6369957172726579760457467641092518093469812639379189096673004406839581915279129556079738776046400882210388513010650484226312444558960308564913310942310797736907508634103 : Int) * 84887031627829124722518209149682889992925182172161013681572368277052650064152302368250383420157743376343772228594997926252426263879968320944889439191040000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogUp - q11EdgeS000G008082P00LogDown) / q11EdgeS000G008082P00LogDown)) + ((q11EdgeS000G008082P00LogK : Rat) * L2.hi)) = N3.frac (6369957172726579760457467641092518093469812639379189096673004406839581915279129556079738776046400882210388513010650484226312444558960308564913310942310797736907508634103) (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689759684095 : Int) * 4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 ≤ (6369957172723296366149115234962065225164367988293974045970461291843141446669332428140297339727385018749164831567229007397177369376397073810656261311070517785003066306057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510903591883907201488562626475947508241085342156969373995338499523257419070005122054744816410578733378269595103598077340926528894489060027813600351879435323991478239232 rfl
  have hInt114 : (6369957172723296366149115234962065225164367988293974045970461291843141446669332428140297339727385018749164831567229007397177369376397073810656261311070517785003066306057 : Int) * 1099511627776 < ((1689759684095 : Int)+1) * 4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633970999318686779103146804660912354694714568593080122175187295254704009843681517019980936526811079919766158245767055776867722271525018143323579296120564676008521760767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogK : Rat) * L2.lo))) = N3.frac (1689759684095) 1099511627776 := root129_rdn_cert (1689759684095 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689759684096 : Int)-1) * 4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 < (6369957172726579760457467641092518093469812639379189096673004406839581915279129556079738776046400882210388513010650484226312444558960308564913310942310797736907508634103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4121033812490914938629037261043554586418250627124522126553154586561529340894987521399322473026790174073902830343771613497169145599673045596034352048271810639363915644927 rfl
  have hInt118 : (6369957172726579760457467641092518093469812639379189096673004406839581915279129556079738776046400882210388513010650484226312444558960308564913310942310797736907508634103 : Int) * 1099511627776 ≤ (1689759684096 : Int) * 4144874591202593980591709431136859862935799910750049496170525794777961428913686639074725752937389813298035753349365133117794251166014078171137179648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23840778711679041962672170093305276517549283625527369617371208216432088018699117675403279910599639224132923005593519620625105566341032575102827599728189360636084355072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogUp - q11EdgeS000G008082P00LogDown) / q11EdgeS000G008082P00LogDown)) + ((q11EdgeS000G008082P00LogK : Rat) * L2.hi))) = N3.frac (1689759684096) 1099511627776 := root129_rup_cert (1689759684096 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G008082P00LogPositive.lo = N3.frac (1689759684095) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G008082P00LogPositive.hi = N3.frac (3300311883) (2147483648) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689759684095 : Int) * 1099511627776 = (1689759684095 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogK : Rat) * L2.lo))) = q11EdgeS000G008082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689759684096 : Int) * 2147483648 = (3300311883 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P00LogY * q11EdgeS000G008082P00LogP6) / ((1 : Rat) - (q11EdgeS000G008082P00LogY ^ 2))))) + ((q11EdgeS000G008082P00LogUp - q11EdgeS000G008082P00LogDown) / q11EdgeS000G008082P00LogDown)) + ((q11EdgeS000G008082P00LogK : Rat) * L2.hi))) = q11EdgeS000G008082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G008082P00LogValue : QI := ⟨((1689759684095 : Rat) / 1099511627776), ((3300311883 : Rat) / 2147483648)⟩
theorem q11EdgeS000G008082P00LogValue_exact : logI q11EdgeS000G008082P00LogArgument = q11EdgeS000G008082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P00LogArgument q11EdgeS000G008082P00LogK q11EdgeS000G008082P00LogPositive q11EdgeS000G008082P00LogValue q11EdgeS000G008082P00LogK_exact q11EdgeS000G008082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00LogArgument = N3.frac (116255262360907988504218060705039084665896641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (116255262360907988504218060705039084665896641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116255262360907988504218060705039084665896640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P00LogPositive.lo = N3.frac (1689759684095) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082P00LogPositive.hi = N3.frac (3300311883) (2147483648) := rfl
  have hBridge11 : q11EdgeS000G008082P00LogValue.lo = N3.frac (1689759684095) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082P00LogValue.hi = N3.frac (3300311883) (2147483648) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689759684095 : Int) * 1099511627776 = (1689759684095 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082P00LogPositive.lo = q11EdgeS000G008082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3300311883 : Int) * 2147483648 = (3300311883 : Int) * 2147483648 := rfl
  have hBridge20 : q11EdgeS000G008082P00LogPositive.hi = q11EdgeS000G008082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P00AtanMagnitude : Rat := ((10781914949448618078879 : Rat) / 74648400950000000000)
def q11EdgeS000G008082P00AtanReduced : Rat := ((74648400950000000000 : Rat) / 10781914949448618078879)
def q11EdgeS000G008082P00AtanRatio : Rat := ((74648400950000000000 : Rat) / 10781914949448618078879)
def q11EdgeS000G008082P00AtanDown : Rat := ((59472263 : Rat) / 8589934592)
def q11EdgeS000G008082P00AtanUp : Rat := ((7612449665 : Rat) / 1099511627776)
def q11EdgeS000G008082P00AtanIndex : Nat := 0
theorem q11EdgeS000G008082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P00AtanArgument = q11EdgeS000G008082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P00AtanArgument = N3.frac (10781914949448618078879) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (10781914949448618078879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781914949448618078879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P00AtanMagnitude = N3.frac (10781914949448618078879) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781914949448618078879 : Int) * 74648400950000000000 = (10781914949448618078879 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P00AtanArgument = q11EdgeS000G008082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P00AtanMagnitude = q11EdgeS000G008082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P00AtanMagnitude = N3.frac (10781914949448618078879) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (10781914949448618078879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10707266548498618078878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (10781914949448618078879 : Int) = (74648400950000000000 : Int) * 1 * (10781914949448618078879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P00AtanMagnitude) = N3.frac (74648400950000000000) (10781914949448618078879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P00AtanReduced = N3.frac (74648400950000000000) (10781914949448618078879) := rfl
  have hInt14 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 10781914949448618078879 = (74648400950000000000 : Int) * 10781914949448618078879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P00AtanMagnitude) = q11EdgeS000G008082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P00AtanIndex_exact : atIdx q11EdgeS000G008082P00AtanReduced = q11EdgeS000G008082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P00AtanReduced = N3.frac (74648400950000000000) (10781914949448618078879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781914949448618078879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781914949448618078878 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 10781914949448618078879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10184727741848618078878 rfl
  have hBridge13 : q11EdgeS000G008082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P00AtanIndex]
theorem q11EdgeS000G008082P00AtanRatio_exact : (q11EdgeS000G008082P00AtanReduced - (q11EdgeS000G008082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P00AtanReduced * ((q11EdgeS000G008082P00AtanIndex : Rat) / 4)) = q11EdgeS000G008082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P00AtanReduced = N3.frac (74648400950000000000) (10781914949448618078879) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 10781914949448618078879) * (10781914949448618078879 : Int) = (74648400950000000000 : Int) * 10781914949448618078879 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P00AtanReduced - ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (10781914949448618078879) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781914949448618078879 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P00AtanReduced * ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P00AtanReduced * ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (10781914949448618078879 : Int) = (74648400950000000000 : Int) * 10781914949448618078879 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P00AtanReduced - ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P00AtanReduced * ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (10781914949448618078879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P00AtanRatio = N3.frac (74648400950000000000) (10781914949448618078879) := rfl
  have hInt35 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781914949448618078879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 10781914949448618078879 = (74648400950000000000 : Int) * 10781914949448618078879 := rfl
  have hBridge38 : ((q11EdgeS000G008082P00AtanReduced - ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P00AtanReduced * ((q11EdgeS000G008082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P00AtanDown_exact : rdn q11EdgeS000G008082P00AtanRatio = q11EdgeS000G008082P00AtanDown := by
  have hBridge1 : q11EdgeS000G008082P00AtanRatio = N3.frac (74648400950000000000) (10781914949448618078879) := rfl
  have hInt2 : 0 < (10781914949448618078879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7612449664 : Int) * 10781914949448618078879 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5203295107373230953344 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((7612449664 : Int)+1) * 10781914949448618078879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5578619842075387125534 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P00AtanRatio) = N3.frac (7612449664) 1099511627776 := root129_rdn_cert (7612449664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7612449664 : Int) * 8589934592 = (59472263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P00AtanRatio) = q11EdgeS000G008082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P00AtanUp_exact : rup q11EdgeS000G008082P00AtanRatio = q11EdgeS000G008082P00AtanUp := by
  have hBridge1 : q11EdgeS000G008082P00AtanRatio = N3.frac (74648400950000000000) (10781914949448618078879) := rfl
  have hInt2 : 0 < (10781914949448618078879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7612449665 : Int)-1) * 10781914949448618078879 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5203295107373230953343 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (7612449665 : Int) * 10781914949448618078879 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5578619842075387125535 rfl
  have hBridge5 : (rup q11EdgeS000G008082P00AtanRatio) = N3.frac (7612449665) 1099511627776 := root129_rup_cert (7612449665 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P00AtanUp = N3.frac (7612449665) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7612449665 : Int) * 1099511627776 = (7612449665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P00AtanRatio) = q11EdgeS000G008082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P00AtanH0 : Rat := ((7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS000G008082P00AtanH1 : Rat := ((34236420285373788466384855763709061725542340194972627825824496763890495616094141307 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS000G008082P00AtanH2 : Rat := ((278392484314257653173233317143304469527223153455176928777293717 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS000G008082P00AtanH3 : Rat := ((538987174465393531794883732051348463035615 : Rat) / (693 * 2 ^ 132))
def q11EdgeS000G008082P00AtanH4 : Rat := ((811624906692623200583 : Rat) / (99 * 2 ^ 66))
def q11EdgeS000G008082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P00AtanP1 : Rat := ((3536950066341169 : Rat) / (1 * 2 ^ 66))
def q11EdgeS000G008082P00AtanP2 : Rat := ((12510015771790799790250704286561 : Rat) / (1 * 2 ^ 132))
def q11EdgeS000G008082P00AtanP3 : Rat := ((44247301113964539827166110056538454393767729809 : Rat) / (1 * 2 ^ 198))
def q11EdgeS000G008082P00AtanP4 : Rat := ((156500494610454560137104969645731384601453929883680060005206721 : Rat) / (1 * 2 ^ 264))
def q11EdgeS000G008082P00AtanP5 : Rat := ((553534434794873018012688563264813582773448391751134996362785114576509957796849 : Rat) / (1 * 2 ^ 330))
def q11EdgeS000G008082P00AtanP6 : Rat := ((1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS000G008082P00AtanH6_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 6 0 = q11EdgeS000G008082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P00AtanH5_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 5 1 = q11EdgeS000G008082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3536950066341169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH6)) = q11EdgeS000G008082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P00AtanDown ^ 2) 5 0 q11EdgeS000G008082P00AtanH6 q11EdgeS000G008082P00AtanH5 q11EdgeS000G008082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2cf87e015ad71194 : q11EdgeS000G008082P00AtanH4 = N3.frac (811624906692623200583) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanH4_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 4 2 = q11EdgeS000G008082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH4 = N3.frac (811624906692623200583) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_2cf87e015ad71194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3536950066341169 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-3536950066341169 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH5) = N3.frac (-3536950066341169) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-3536950066341169 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (811624906692623200583 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH5)) = N3.frac (811624906692623200583) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (811624906692623200583 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (811624906692623200583 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH5)) = q11EdgeS000G008082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P00AtanDown ^ 2) 4 1 q11EdgeS000G008082P00AtanH5 q11EdgeS000G008082P00AtanH4 q11EdgeS000G008082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d94f9764cec106d1 : q11EdgeS000G008082P00AtanH3 = N3.frac (538987174465393531794883732051348463035615) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanH3_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 3 3 = q11EdgeS000G008082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH3 = N3.frac (538987174465393531794883732051348463035615) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_d94f9764cec106d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P00AtanH4 = N3.frac (811624906692623200583) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_2cf87e015ad71194
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3536950066341169 : Int) * (811624906692623200583 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-2870676767570618728806588653197701527 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH4) = N3.frac (-2870676767570618728806588653197701527) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-2870676767570618728806588653197701527 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (538987174465393531794883732051348463035615 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH4)) = N3.frac (538987174465393531794883732051348463035615) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (538987174465393531794883732051348463035615 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (538987174465393531794883732051348463035615 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH4)) = q11EdgeS000G008082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P00AtanDown ^ 2) 3 2 q11EdgeS000G008082P00AtanH4 q11EdgeS000G008082P00AtanH3 q11EdgeS000G008082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37189a2987936b19 : q11EdgeS000G008082P00AtanH2 = N3.frac (278392484314257653173233317143304469527223153455176928777293717) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanH2_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 2 4 = q11EdgeS000G008082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH2 = N3.frac (278392484314257653173233317143304469527223153455176928777293717) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_37189a2987936b19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P00AtanH3 = N3.frac (538987174465393531794883732051348463035615) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_d94f9764cec106d1
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3536950066341169 : Int) * (538987174465393531794883732051348463035615 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-1906370722482412882323070960390271949703043538385987733935 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH3) = N3.frac (-1906370722482412882323070960390271949703043538385987733935) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-1906370722482412882323070960390271949703043538385987733935 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (278392484314257653173233317143304469527223153455176928777293717 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH3)) = N3.frac (278392484314257653173233317143304469527223153455176928777293717) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (278392484314257653173233317143304469527223153455176928777293717 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (278392484314257653173233317143304469527223153455176928777293717 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH3)) = q11EdgeS000G008082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P00AtanDown ^ 2) 2 3 q11EdgeS000G008082P00AtanH3 q11EdgeS000G008082P00AtanH2 q11EdgeS000G008082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_052df8f2dfbe8fd3 : q11EdgeS000G008082P00AtanH1 = N3.frac (34236420285373788466384855763709061725542340194972627825824496763890495616094141307) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanH1_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 1 5 = q11EdgeS000G008082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH1 = N3.frac (34236420285373788466384855763709061725542340194972627825824496763890495616094141307) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_052df8f2dfbe8fd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P00AtanH2 = N3.frac (278392484314257653173233317143304469527223153455176928777293717) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_37189a2987936b19
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3536950066341169 : Int) * (278392484314257653173233317143304469527223153455176928777293717 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-984660315864196456613083659778868512528870963974149362321675569258555842135173 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH2) = N3.frac (-984660315864196456613083659778868512528870963974149362321675569258555842135173) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-984660315864196456613083659778868512528870963974149362321675569258555842135173 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (34236420285373788466384855763709061725542340194972627825824496763890495616094141307 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH2)) = N3.frac (34236420285373788466384855763709061725542340194972627825824496763890495616094141307) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (34236420285373788466384855763709061725542340194972627825824496763890495616094141307 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (34236420285373788466384855763709061725542340194972627825824496763890495616094141307 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH2)) = q11EdgeS000G008082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P00AtanDown ^ 2) 1 4 q11EdgeS000G008082P00AtanH2 q11EdgeS000G008082P00AtanH1 q11EdgeS000G008082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e660609f8b76e60 : q11EdgeS000G008082P00AtanH0 = N3.frac (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanH0_exact : hsum (-q11EdgeS000G008082P00AtanDown ^ 2) 0 6 = q11EdgeS000G008082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge8 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (-3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P00AtanH0 = N3.frac (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_3e660609f8b76e60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P00AtanH1 = N3.frac (34236420285373788466384855763709061725542340194972627825824496763890495616094141307) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_052df8f2dfbe8fd3
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3536950066341169 : Int) * (34236420285373788466384855763709061725542340194972627825824496763890495616094141307 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-121092508999636965223190644412139301131003910918244443518722006796167992622556640256854198357567883 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH1) = N3.frac (-121092508999636965223190644412139301131003910918244443518722006796167992622556640256854198357567883) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-121092508999636965223190644412139301131003910918244443518722006796167992622556640256854198357567883 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH1)) = N3.frac (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P00AtanDown ^ 2)) * q11EdgeS000G008082P00AtanH1)) = q11EdgeS000G008082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P00AtanDown ^ 2) 0 5 q11EdgeS000G008082P00AtanH1 q11EdgeS000G008082P00AtanH0 q11EdgeS000G008082P00AtanH1_exact hBridge33
theorem q11EdgeS000G008082P00AtanP0_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71aafe0931727003 : q11EdgeS000G008082P00AtanP1 = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanP1_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP1 = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_71aafe0931727003
  have hBridge2 : q11EdgeS000G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge10 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3536950066341169 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00AtanP0 * (q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3536950066341169 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (3536950066341169 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P00AtanP0 * (q11EdgeS000G008082P00AtanDown ^ 2)) = q11EdgeS000G008082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00AtanDown ^ 2) 0 q11EdgeS000G008082P00AtanP0 q11EdgeS000G008082P00AtanP1 q11EdgeS000G008082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac40f35b51032927 : q11EdgeS000G008082P00AtanP2 = N3.frac (12510015771790799790250704286561) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanP2_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP2 = N3.frac (12510015771790799790250704286561) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_ac40f35b51032927
  have hBridge2 : q11EdgeS000G008082P00AtanP1 = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_71aafe0931727003
  have hBridge3 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge10 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3536950066341169 : Int) * (3536950066341169 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (12510015771790799790250704286561 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00AtanP1 * (q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (12510015771790799790250704286561) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12510015771790799790250704286561 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (12510015771790799790250704286561 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P00AtanP1 * (q11EdgeS000G008082P00AtanDown ^ 2)) = q11EdgeS000G008082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00AtanDown ^ 2) 1 q11EdgeS000G008082P00AtanP1 q11EdgeS000G008082P00AtanP2 q11EdgeS000G008082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_866290e62b3c53dd : q11EdgeS000G008082P00AtanP3 = N3.frac (44247301113964539827166110056538454393767729809) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanP3_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP3 = N3.frac (44247301113964539827166110056538454393767729809) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_866290e62b3c53dd
  have hBridge2 : q11EdgeS000G008082P00AtanP2 = N3.frac (12510015771790799790250704286561) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_ac40f35b51032927
  have hBridge3 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge10 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12510015771790799790250704286561 : Int) * (3536950066341169 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (44247301113964539827166110056538454393767729809 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00AtanP2 * (q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (44247301113964539827166110056538454393767729809) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44247301113964539827166110056538454393767729809 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (44247301113964539827166110056538454393767729809 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P00AtanP2 * (q11EdgeS000G008082P00AtanDown ^ 2)) = q11EdgeS000G008082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00AtanDown ^ 2) 2 q11EdgeS000G008082P00AtanP2 q11EdgeS000G008082P00AtanP3 q11EdgeS000G008082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03467bc7b5d48d83 : q11EdgeS000G008082P00AtanP4 = N3.frac (156500494610454560137104969645731384601453929883680060005206721) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanP4_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP4 = N3.frac (156500494610454560137104969645731384601453929883680060005206721) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_03467bc7b5d48d83
  have hBridge2 : q11EdgeS000G008082P00AtanP3 = N3.frac (44247301113964539827166110056538454393767729809) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_866290e62b3c53dd
  have hBridge3 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge10 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44247301113964539827166110056538454393767729809 : Int) * (3536950066341169 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (156500494610454560137104969645731384601453929883680060005206721 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00AtanP3 * (q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (156500494610454560137104969645731384601453929883680060005206721) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156500494610454560137104969645731384601453929883680060005206721 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (156500494610454560137104969645731384601453929883680060005206721 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P00AtanP3 * (q11EdgeS000G008082P00AtanDown ^ 2)) = q11EdgeS000G008082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00AtanDown ^ 2) 3 q11EdgeS000G008082P00AtanP3 q11EdgeS000G008082P00AtanP4 q11EdgeS000G008082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf017272ba5144e3 : q11EdgeS000G008082P00AtanP5 = N3.frac (553534434794873018012688563264813582773448391751134996362785114576509957796849) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanP5_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP5 = N3.frac (553534434794873018012688563264813582773448391751134996362785114576509957796849) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_cf017272ba5144e3
  have hBridge2 : q11EdgeS000G008082P00AtanP4 = N3.frac (156500494610454560137104969645731384601453929883680060005206721) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_03467bc7b5d48d83
  have hBridge3 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge10 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156500494610454560137104969645731384601453929883680060005206721 : Int) * (3536950066341169 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (553534434794873018012688563264813582773448391751134996362785114576509957796849 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00AtanP4 * (q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (553534434794873018012688563264813582773448391751134996362785114576509957796849) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553534434794873018012688563264813582773448391751134996362785114576509957796849 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (553534434794873018012688563264813582773448391751134996362785114576509957796849 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P00AtanP4 * (q11EdgeS000G008082P00AtanDown ^ 2)) = q11EdgeS000G008082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00AtanDown ^ 2) 4 q11EdgeS000G008082P00AtanP4 q11EdgeS000G008082P00AtanP5 q11EdgeS000G008082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e5401b52d056adb2 : q11EdgeS000G008082P00AtanP6 = N3.frac (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanP6_exact : (q11EdgeS000G008082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P00AtanP6 = N3.frac (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_e5401b52d056adb2
  have hBridge2 : q11EdgeS000G008082P00AtanP5 = N3.frac (553534434794873018012688563264813582773448391751134996362785114576509957796849) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_cf017272ba5144e3
  have hBridge3 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59472263 : Int) * (59472263 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (3536950066341169 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P00AtanDown ^ 2) = (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanDown) := pow_two q11EdgeS000G008082P00AtanDown
  have hBridge10 : (q11EdgeS000G008082P00AtanDown ^ 2) = N3.frac (3536950066341169) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (553534434794873018012688563264813582773448391751134996362785114576509957796849 : Int) * (3536950066341169 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P00AtanP5 * (q11EdgeS000G008082P00AtanDown ^ 2)) = N3.frac (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P00AtanP5 * (q11EdgeS000G008082P00AtanDown ^ 2)) = q11EdgeS000G008082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P00AtanDown ^ 2) 5 q11EdgeS000G008082P00AtanP5 q11EdgeS000G008082P00AtanP6 q11EdgeS000G008082P00AtanP5_exact hBridge19
def q11EdgeS000G008082P00AtanSeries : QI := ⟨((432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Rat) / (45045 * 2 ^ 429)), ((432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS000G008082P00AtanShifted : QI := ⟨((432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Rat) / (45045 * 2 ^ 429)), ((432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS000G008082P00AtanPositive : QI := ⟨((1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309 : Rat) / (859165191650390625 * 2 ^ 429)), ((1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363 : Rat) / (859165191650390625 * 2 ^ 429))⟩
def q11EdgeS000G008082P00AtanValue : QI := ⟨((1719496498143 : Rat) / 1099511627776), ((1719496498145 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_734a7e10f9522ff9 : q11EdgeS000G008082P00AtanSeries.lo = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44161e018eb64b91 : q11EdgeS000G008082P00AtanSeries.hi = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanSeries_exact : atser q11EdgeS000G008082P00AtanRatio = q11EdgeS000G008082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P00AtanRatio q11EdgeS000G008082P00AtanDown q11EdgeS000G008082P00AtanUp q11EdgeS000G008082P00AtanH0 q11EdgeS000G008082P00AtanP6 q11EdgeS000G008082P00AtanSeries
    q11EdgeS000G008082P00AtanDown_exact q11EdgeS000G008082P00AtanUp_exact q11EdgeS000G008082P00AtanH0_exact q11EdgeS000G008082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00AtanDown = N3.frac (59472263) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G008082P00AtanUp = N3.frac (7612449665) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P00AtanH0 = N3.frac (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_3e660609f8b76e60
  have hBridge7 : q11EdgeS000G008082P00AtanP6 = N3.frac (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_e5401b52d056adb2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (59472263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59472263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59472263 : Int) * (7578702668864136680985497026318145891647601074134062847771776429203690974233215017329216304186523932277 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (450722598321489847959516578334910694140435634399983482941212051774802790190323986846152709626468952356171932851 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanH0) = N3.frac (450722598321489847959516578334910694140435634399983482941212051774802790190323986846152709626468952356171932851) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59472263 : Int) * (1957823655869847607106130035359298521508737937473005395325605546519299492034175610933627176481 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) = N3.frac (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) / (13 : Rat)) = N3.frac (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((450722598321489847959516578334910694140435634399983482941212051774802790190323986846152709626468952356171932851 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanH0) - ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) / (13 : Rat))) = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((450722598321489847959516578334910694140435634399983482941212051774802790190323986846152709626468952356171932851 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (116436203369513070659736434375087501166678819415472132271223383696854513966022896921630350983625446503 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (432346949812643504567948011317036658711860403554930484259640253241319522415791782096361265672031633535503974851376092480128240068127 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanH0) + ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) / (13 : Rat))) = N3.frac (432346949812643504567948011317036658711860403554930484259640253241319522415791782096361265672031633535503974851376092480128240068127) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7612449665 : Int) * 8589934592 - (59472263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS000G008082P00AtanUp - q11EdgeS000G008082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((432346949812643504567948011317036658711860403554930484259640253241319522415791782096361265672031633535503974851376092480128240068127 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanH0) + ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P00AtanUp - q11EdgeS000G008082P00AtanDown)) = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P00AtanSeries.lo = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_734a7e10f9522ff9
  have hBridge52 : q11EdgeS000G008082P00AtanSeries.hi = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_44161e018eb64b91
  have hInt53 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanH0) - ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) / (13 : Rat))) = q11EdgeS000G008082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanH0) + ((q11EdgeS000G008082P00AtanDown * q11EdgeS000G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P00AtanUp - q11EdgeS000G008082P00AtanDown)) = q11EdgeS000G008082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1027e48aade43931 : q11EdgeS000G008082P00AtanShifted.lo = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_648ce32ebdbfd0d1 : q11EdgeS000G008082P00AtanShifted.hi = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanShifted_exact : atanS q11EdgeS000G008082P00AtanReduced = q11EdgeS000G008082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P00AtanReduced q11EdgeS000G008082P00AtanRatio q11EdgeS000G008082P00AtanIndex q11EdgeS000G008082P00AtanSeries q11EdgeS000G008082P00AtanShifted
    q11EdgeS000G008082P00AtanIndex_exact q11EdgeS000G008082P00AtanRatio_exact q11EdgeS000G008082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00AtanSeries.lo = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_734a7e10f9522ff9
  have hBridge5 : q11EdgeS000G008082P00AtanSeries.hi = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_44161e018eb64b91
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P00AtanSeries.lo) = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P00AtanSeries.hi) = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P00AtanShifted.lo = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1027e48aade43931
  have hBridge17 : q11EdgeS000G008082P00AtanShifted.hi = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_648ce32ebdbfd0d1
  have hInt18 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P00AtanSeries.lo) = q11EdgeS000G008082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P00AtanSeries.hi) = q11EdgeS000G008082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_01a0ba735afe6928 : q11EdgeS000G008082P00AtanPositive.lo = N3.frac (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_874d47c706935e8a : q11EdgeS000G008082P00AtanPositive.hi = N3.frac (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS000G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P00AtanPositive_exact : atanP q11EdgeS000G008082P00AtanMagnitude = q11EdgeS000G008082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P00AtanMagnitude q11EdgeS000G008082P00AtanReduced q11EdgeS000G008082P00AtanShifted q11EdgeS000G008082P00AtanPositive
    q11EdgeS000G008082P00AtanReduced_exact q11EdgeS000G008082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00AtanMagnitude = N3.frac (10781914949448618078879) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (10781914949448618078879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10707266548498618078878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P00AtanShifted.lo = N3.frac (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1027e48aade43931
  have hBridge24 : q11EdgeS000G008082P00AtanShifted.hi = N3.frac (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_648ce32ebdbfd0d1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (432346949869439132379678869432784158273811414238124623633659966686366910460407735286668204935748613485945287652660398330476096923167 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309 : Int) * 100000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P00AtanShifted.hi) = N3.frac (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (432346949812643504567948010510133769361134823882956994040283870156235303866569905456783216652829851750965299184477760163603895802337 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363 : Int) * 200000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P00AtanShifted.lo) = N3.frac (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P00AtanPositive.lo = N3.frac (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_01a0ba735afe6928
  have hBridge46 : q11EdgeS000G008082P00AtanPositive.hi = N3.frac (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_874d47c706935e8a
  have hInt47 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P00AtanShifted.hi) = q11EdgeS000G008082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P00AtanShifted.lo) = q11EdgeS000G008082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P00AtanValue_exact : atanI q11EdgeS000G008082P00AtanArgument = q11EdgeS000G008082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P00AtanArgument q11EdgeS000G008082P00AtanMagnitude q11EdgeS000G008082P00AtanPositive q11EdgeS000G008082P00AtanValue
    q11EdgeS000G008082P00AtanMagnitude_exact q11EdgeS000G008082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00AtanArgument = N3.frac (10781914949448618078879) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (10781914949448618078879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781914949448618078879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P00AtanPositive.lo = N3.frac (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_01a0ba735afe6928
  have hBridge10 : q11EdgeS000G008082P00AtanPositive.hi = N3.frac (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_874d47c706935e8a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719496498143 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) ≤ (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 706917201175022388806788684042635602767570939050227511774245707298375094622281144173265744683014757507338032756414101290748810884152645642075766784 rfl
  have hInt13 : (1862714445727121297160521265199252262299825431094313010482836621564907413262250728321403560813284892362831139370742173024686296932490256135937809309 : Int) * 1099511627776 < ((1719496498143 : Int)+1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 484173443391247536784772317970811256795248618714814389132834492027049260027304638734560174687264242731051813070272985701859649915847354357924233215 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P00AtanPositive.lo) = N3.frac (1719496498143) 1099511627776 := root129_rdn_cert (1719496498143 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719496498145 : Int)-1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) < (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 706917207723112472907891243078022296632989278647219305202799503363697869425104337354038186658758460909505709035960274698501108687365871714265202687 rfl
  have hInt17 : (1862714445728204587797041042971236947287598387135019275801642542483961268217260636265164414205088248098792464182211919736519576901995967877053195363 : Int) * 1099511627776 ≤ (1719496498145 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 484173436843157452683669758935424562929830279117822595704280695961726485224481445553787732711520539328884136790726812294107352112634128285734797312 rfl
  have hBridge18 : (rup q11EdgeS000G008082P00AtanPositive.hi) = N3.frac (1719496498145) 1099511627776 := root129_rup_cert (1719496498145 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P00AtanValue.lo = N3.frac (1719496498143) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082P00AtanValue.hi = N3.frac (1719496498145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719496498143 : Int) * 1099511627776 = (1719496498143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P00AtanPositive.lo) = q11EdgeS000G008082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719496498145 : Int) * 1099511627776 = (1719496498145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P00AtanPositive.hi) = q11EdgeS000G008082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P00 : EV := ⟨⟨((-261694936225 : Rat) / 549755813888), ((-8177966757 : Rat) / 17179869184)⟩, ⟨((1689759684095 : Rat) / 2199023255552), ((3300311883 : Rat) / 4294967296)⟩, ⟨((1719496498143 : Rat) / 1099511627776), ((1719496498145 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082P00AtU_exact : edge q11EdgeS000G008082P00U q11EdgeS000G008082Y = q11EdgeS000G008082P00 := by
  refine q11Edge082_exact q11EdgeS000G008082P00U q11EdgeS000G008082Y q11EdgeS000G008082P00LogArgument q11EdgeS000G008082P00AtanArgument q11EdgeS000G008082P00LogValue q11EdgeS000G008082P00AtanValue q11EdgeS000G008082P00
    q11EdgeS000G008082P00LogArgument_exact q11EdgeS000G008082P00AtanArgument_exact q11EdgeS000G008082P00LogValue_exact q11EdgeS000G008082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P00U = N3.frac (10781914949448618078879) (5000212520118395605000) := rfl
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
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (10781914949448618078879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781914949448618078879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P00LogValue.lo = N3.frac (1689759684095) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082P00LogValue.hi = N3.frac (3300311883) (2147483648) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689759684095 : Int) * (2199023255552 : Int) = (1689759684095 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) = N3.frac (1689759684095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3300311883 : Int) * (4294967296 : Int) = (3300311883 : Int) * 2 * 2147483648 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) = N3.frac (3300311883) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P00AtanValue.lo = N3.frac (1719496498143) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082P00AtanValue.hi = N3.frac (1719496498145) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689759684095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509263571457 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509263571457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781914949448618078879 : Int) * (-509263571457 : Int) * (10995583614442624599790148648960000 : Int) = (-5490836514301822855763097678956703 : Int) * 5000212520118395605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5490836514301822855763097678956703) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1719496498143 : Int) * (8590299698783300468586053632 : Int) = (200558850039843116306015625 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.lo) = N3.frac (200558850039843116306015625) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5490836514301822855763097678956703 : Int) * 8590299698783300468586053632 + (200558850039843116306015625 : Int) * 10995583614442624599790148648960000) * (10995583614442624599790148648960000 : Int) = (-5234121186250823666891397678956703 : Int) * 10995583614442624599790148648960000 * 8590299698783300468586053632 := rfl
  have hBridge57 : ((q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.lo)) = N3.frac (-5234121186250823666891397678956703) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3300311883 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-994655413 : Int) * 4294967296 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) - (1 : Rat)) = N3.frac (-994655413) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21475749246958251171465134080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781914949448618078879 : Int) * (-994655413 : Int) * (21475749246958251171465134080000 : Int) = (-10724290066974689337526658322027 : Int) * 5000212520118395605000 * 4294967296 := rfl
  have hBridge67 : (q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10724290066974689337526658322027) (21475749246958251171465134080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1719496498145 : Int) * (8590299698783300468586053632 : Int) = (200558850040076392558984375 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.hi) = N3.frac (200558850040076392558984375) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21475749246958251171465134080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21475749246958251171465134080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10724290066974689337526658322027 : Int) * 8590299698783300468586053632 + (200558850040076392558984375 : Int) * 21475749246958251171465134080000) * (21475749246958251171465134080000 : Int) = (-10222892941874498356129197384527 : Int) * 21475749246958251171465134080000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.hi)) = N3.frac (-10222892941874498356129197384527) (21475749246958251171465134080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995583614442624599790148648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-523389872450 : Int) * 10995583614442624599790148648960000 ≤ (-5234121186250823666891397678956703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4944066522892338344281448195817472 rfl
  have hInt80 : (-5234121186250823666891397678956703 : Int) * 1099511627776 < ((-523389872450 : Int)+1) * 10995583614442624599790148648960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6051517091550286255508700453142527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.lo))) = N3.frac (-523389872450) 1099511627776 := root129_rdn_cert (-523389872450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21475749246958251171465134080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-523389872448 : Int)-1) * 21475749246958251171465134080000 < (-10222892941874498356129197384527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11975841610191391760199396098047 rfl
  have hInt84 : (-10222892941874498356129197384527 : Int) * 1099511627776 ≤ (-523389872448 : Int) * 21475749246958251171465134080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9499907636766859411265737981952 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.hi))) = N3.frac (-523389872448) 1099511627776 := root129_rup_cert (-523389872448 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P00.g.lo = N3.frac (-261694936225) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-523389872450 : Int) * 549755813888 = (-261694936225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.lo))) = q11EdgeS000G008082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P00.g.hi = N3.frac (-8177966757) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-523389872448 : Int) * 17179869184 = (-8177966757 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P00AtanValue.hi))) = q11EdgeS000G008082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P00.l.lo = N3.frac (1689759684095) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689759684095 : Int) * 2199023255552 = (1689759684095 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.lo) = q11EdgeS000G008082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P00.l.hi = N3.frac (3300311883) (4294967296) := rfl
  have hInt102 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3300311883 : Int) * 4294967296 = (3300311883 : Int) * 4294967296 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P00LogValue.hi) = q11EdgeS000G008082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P00.a.lo = N3.frac (1719496498143) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719496498143 : Int) * 1099511627776 = (1719496498143 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082P00AtanValue.lo = q11EdgeS000G008082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P00.a.hi = N3.frac (1719496498145) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719496498145 : Int) * 1099511627776 = (1719496498145 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082P00AtanValue.hi = q11EdgeS000G008082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P00_exact : edge (q11EdgeS000G008082X - pinnedEdge 0) q11EdgeS000G008082Y = q11EdgeS000G008082P00 := by
  rw [q11EdgeS000G008082P00U_exact]
  exact q11EdgeS000G008082P00AtU_exact

end Li2Lean.P0.Q11Data
end
