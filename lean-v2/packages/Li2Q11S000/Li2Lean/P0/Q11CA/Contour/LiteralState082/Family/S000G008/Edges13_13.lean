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
def q11EdgeS000G008082F04U : Rat := ((34532924420010997202629 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082F04LogArgument : Rat := ((1192528441381956259495339985538825663284511641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082F04AtanArgument : Rat := ((150798796593934485601 : Rat) / 325975550000000000)
theorem q11EdgeS000G008082F04U_exact : q11EdgeS000G008082X + frequencyEdge 4 = q11EdgeS000G008082F04U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 2 + (9 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (34532924420010997202629 : Int) * 5000212520118395605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G008082X + frequencyEdge 4) = N3.frac (34532924420010997202629) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082F04U = N3.frac (34532924420010997202629) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34532924420010997202629 : Int) * 5000212520118395605000 = (34532924420010997202629 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X + frequencyEdge 4) = q11EdgeS000G008082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082F04LogArgument_exact : q11EdgeS000G008082F04U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082F04LogArgument := by
  have hBridge1 : q11EdgeS000G008082F04U = N3.frac (34532924420010997202629) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34532924420010997202629 : Int) * (34532924420010997202629 : Int) * (25002125246348756772881966719283316025000000 : Int) = (1192522868998191867534437485538825663284511641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082F04U * q11EdgeS000G008082F04U) = N3.frac (1192522868998191867534437485538825663284511641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04U ^ 2) = (q11EdgeS000G008082F04U * q11EdgeS000G008082F04U) := pow_two q11EdgeS000G008082F04U
  have hBridge8 : (q11EdgeS000G008082F04U ^ 2) = N3.frac (1192522868998191867534437485538825663284511641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192522868998191867534437485538825663284511641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (1192528441381956259495339985538825663284511641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082F04U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (1192528441381956259495339985538825663284511641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082F04LogArgument = N3.frac (1192528441381956259495339985538825663284511641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192528441381956259495339985538825663284511641 : Int) * 25002125246348756772881966719283316025000000 = (1192528441381956259495339985538825663284511641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082F04U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082F04AtanArgument_exact : q11EdgeS000G008082F04U / q11EdgeS000G008082Y = q11EdgeS000G008082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G008082F04U = N3.frac (34532924420010997202629) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (325975550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34532924420010997202629 : Int) * 1000042504023679121 * (325975550000000000 : Int) = (150798796593934485601 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082F04U / q11EdgeS000G008082Y) = N3.frac (150798796593934485601) (325975550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082F04AtanArgument = N3.frac (150798796593934485601) (325975550000000000) := rfl
  have hInt10 : (325975550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (325975550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (150798796593934485601 : Int) * 325975550000000000 = (150798796593934485601 : Int) * 325975550000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082F04U / q11EdgeS000G008082Y) = q11EdgeS000G008082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082F04LogK : Int := 6
def q11EdgeS000G008082F04LogDown : Rat := ((819429645251 : Rat) / 1099511627776)
def q11EdgeS000G008082F04LogUp : Rat := ((204857411313 : Rat) / 274877906944)
def q11EdgeS000G008082F04LogY : Rat := ((-280081982525 : Rat) / 1918941273027)
theorem q11EdgeS000G008082F04LogK_exact : logRed q11EdgeS000G008082F04LogArgument = q11EdgeS000G008082F04LogK := by
  have hBridge1 : q11EdgeS000G008082F04LogArgument = N3.frac (1192528441381956259495339985538825663284511641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8083408651549390510008312667345758558793961 : Int) * 1192528441381956259495339985538825663284511641 + (-385555012836093626129549787625808161910072793 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082F04LogArgument.num = (1192528441381956259495339985538825663284511641 : Int) ∧ q11EdgeS000G008082F04LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (8083408651549390510008312667345758558793961) (-385555012836093626129549787625808161910072793) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192528441381956259495339985538825663284511641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192528441381956259495339985538825663284511641 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192528441381956259495339985538825663284511641 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800068007883160216732222935017066112800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192528441381956259495339985538825663284511641 : Int) * 1 * (800068007883160216732222935017066112800000000 : Int) = (1192528441381956259495339985538825663284511641 : Int) * 25002125246348756772881966719283316025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192528441381956259495339985538825663284511641) (800068007883160216732222935017066112800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (800068007883160216732222935017066112800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800068007883160216732222935017066112799999999 rfl
  have hInt41 : (4 : Int) * 800068007883160216732222935017066112800000000 < (1192528441381956259495339985538825663284511641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377313292613227911557128216548212538653534922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G008082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192528441381956259495339985538825663284511641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G008082F04LogDown_exact : rdn (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK) = q11EdgeS000G008082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogArgument = N3.frac (1192528441381956259495339985538825663284511641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600136015766320433464445870034132225600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192528441381956259495339985538825663284511641 : Int) * 1 * (1600136015766320433464445870034132225600000000 : Int) = (1192528441381956259495339985538825663284511641 : Int) * 25002125246348756772881966719283316025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK) = N3.frac (1192528441381956259495339985538825663284511641) (1600136015766320433464445870034132225600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600136015766320433464445870034132225600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819429645251 : Int) * 1600136015766320433464445870034132225600000000 ≤ (1192528441381956259495339985538825663284511641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306430125590095582973484600401172379530940416 rfl
  have hInt18 : (1192528441381956259495339985538825663284511641 : Int) * 1099511627776 < ((819429645251 : Int)+1) * 1600136015766320433464445870034132225600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1293705890176224850490961269632959846069059583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK)) = N3.frac (819429645251) 1099511627776 := root129_rdn_cert (819429645251 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F04LogDown = N3.frac (819429645251) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819429645251 : Int) * 1099511627776 = (819429645251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK)) = q11EdgeS000G008082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F04LogUp_exact : rup (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK) = q11EdgeS000G008082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogArgument = N3.frac (1192528441381956259495339985538825663284511641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600136015766320433464445870034132225600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192528441381956259495339985538825663284511641 : Int) * 1 * (1600136015766320433464445870034132225600000000 : Int) = (1192528441381956259495339985538825663284511641 : Int) * 25002125246348756772881966719283316025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK) = N3.frac (1192528441381956259495339985538825663284511641) (1600136015766320433464445870034132225600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600136015766320433464445870034132225600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819429645252 : Int)-1) * 1600136015766320433464445870034132225600000000 < (1192528441381956259495339985538825663284511641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306430125590095582973484600401172379530940415 rfl
  have hInt18 : (1192528441381956259495339985538825663284511641 : Int) * 1099511627776 ≤ (819429645252 : Int) * 1600136015766320433464445870034132225600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1293705890176224850490961269632959846069059584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK)) = N3.frac (819429645252) 1099511627776 := root129_rup_cert (819429645252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F04LogUp = N3.frac (204857411313) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819429645252 : Int) * 274877906944 = (204857411313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082F04LogArgument / pow2z q11EdgeS000G008082F04LogK)) = q11EdgeS000G008082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F04LogY_exact : logCoordinate q11EdgeS000G008082F04LogDown = q11EdgeS000G008082F04LogY := by
  have hBridge1 : q11EdgeS000G008082F04LogDown = N3.frac (819429645251) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819429645251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280081982525 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082F04LogDown - (1 : Rat)) = N3.frac (-280081982525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819429645251 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918941273027 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082F04LogDown + (1 : Rat)) = N3.frac (1918941273027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280081982525 : Int) * 1099511627776 * (1918941273027 : Int) = (-280081982525 : Int) * 1099511627776 * (1918941273027 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082F04LogDown - (1 : Rat)) / (q11EdgeS000G008082F04LogDown + (1 : Rat))) = N3.frac (-280081982525) (1918941273027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082F04LogDown = ((q11EdgeS000G008082F04LogDown - (1 : Rat)) / (q11EdgeS000G008082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082F04LogDown = N3.frac (-280081982525) (1918941273027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt23 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280081982525 : Int) * 1918941273027 = (-280081982525 : Int) * 1918941273027 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082F04LogDown = q11EdgeS000G008082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082F04LogH0 : Rat := ((52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348 : Rat) / 52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973)
def q11EdgeS000G008082F04LogH1 : Rat := ((4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679 : Rat) / 14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037)
def q11EdgeS000G008082F04LogH2 : Rat := ((3904175045119194777805556137678105341480591673014880518887664436229139506528 : Rat) / 19223427879021844076715299878616475272628170174694772839259976522864323298265)
def q11EdgeS000G008082F04LogH3 : Rat := ((151670020924140112817279949224022936744901366549351 : Rat) / 1044088856557965947115345812542680434833709732292957)
def q11EdgeS000G008082F04LogH4 : Rat := ((4579078328334169620394516 : Rat) / 40505691702591316935170019)
def q11EdgeS000G008082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F04LogP1 : Rat := ((78445916935134405375625 : Rat) / 3682335609326483357742729)
def q11EdgeS000G008082F04LogP2 : Rat := ((6153761883794006900088810512223746897344140625 : Rat) / 13559595539713843469030465097956888764074152367441)
def q11EdgeS000G008082F04LogP3 : Rat := ((482737493574700886612681814662389129666277308933491451910595947265625 : Rat) / 49930981503952841757702077606796039669164078375830578803272666293154086489)
def q11EdgeS000G008082F04LogP4 : Rat := ((37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625 : Rat) / 183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481)
def q11EdgeS000G008082F04LogP5 : Rat := ((2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625 : Rat) / 677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649)
def q11EdgeS000G008082F04LogP6 : Rat := ((233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625 : Rat) / 2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121)
theorem q11EdgeS000G008082F04LogH6_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 6 0 = q11EdgeS000G008082F04LogH6 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082F04LogH5_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 5 1 = q11EdgeS000G008082F04LogH5 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78445916935134405375625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682335609326483357742729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH6)) = q11EdgeS000G008082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 5 0 q11EdgeS000G008082F04LogH6 q11EdgeS000G008082F04LogH5 q11EdgeS000G008082F04LogH6_exact hBridge32
theorem q11EdgeS000G008082F04LogH4_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 4 2 = q11EdgeS000G008082F04LogH4 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH4 = N3.frac (4579078328334169620394516) (40505691702591316935170019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40505691702591316935170019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78445916935134405375625 : Int) * (1 : Int) * (40505691702591316935170019 : Int) = (78445916935134405375625 : Int) * 3682335609326483357742729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH5) = N3.frac (78445916935134405375625) (40505691702591316935170019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40505691702591316935170019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40505691702591316935170019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40505691702591316935170019 + (78445916935134405375625 : Int) * 9) * (40505691702591316935170019 : Int) = (4579078328334169620394516 : Int) * 9 * 40505691702591316935170019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH5)) = N3.frac (4579078328334169620394516) (40505691702591316935170019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40505691702591316935170019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40505691702591316935170019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4579078328334169620394516 : Int) * 40505691702591316935170019 = (4579078328334169620394516 : Int) * 40505691702591316935170019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH5)) = q11EdgeS000G008082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 4 1 q11EdgeS000G008082F04LogH5 q11EdgeS000G008082F04LogH4 q11EdgeS000G008082F04LogH5_exact hBridge32
theorem q11EdgeS000G008082F04LogH3_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 3 3 = q11EdgeS000G008082F04LogH3 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH3 = N3.frac (151670020924140112817279949224022936744901366549351) (1044088856557965947115345812542680434833709732292957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F04LogH4 = N3.frac (4579078328334169620394516) (40505691702591316935170019) := rfl
  have hInt19 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40505691702591316935170019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149155550936852278159335116077525776404815676041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78445916935134405375625 : Int) * (4579078328334169620394516 : Int) * (149155550936852278159335116077525776404815676041851 : Int) = (359209998183976379706404735213880048583670072500 : Int) * 3682335609326483357742729 * 40505691702591316935170019 := rfl
  have hBridge23 : ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH4) = N3.frac (359209998183976379706404735213880048583670072500) (149155550936852278159335116077525776404815676041851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149155550936852278159335116077525776404815676041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1044088856557965947115345812542680434833709732292957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149155550936852278159335116077525776404815676041851 + (359209998183976379706404735213880048583670072500 : Int) * 7) * (1044088856557965947115345812542680434833709732292957 : Int) = (151670020924140112817279949224022936744901366549351 : Int) * 7 * 149155550936852278159335116077525776404815676041851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH4)) = N3.frac (151670020924140112817279949224022936744901366549351) (1044088856557965947115345812542680434833709732292957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1044088856557965947115345812542680434833709732292957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044088856557965947115345812542680434833709732292957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151670020924140112817279949224022936744901366549351 : Int) * 1044088856557965947115345812542680434833709732292957 = (151670020924140112817279949224022936744901366549351 : Int) * 1044088856557965947115345812542680434833709732292957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH4)) = q11EdgeS000G008082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 3 2 q11EdgeS000G008082F04LogH4 q11EdgeS000G008082F04LogH3 q11EdgeS000G008082F04LogH4_exact hBridge32
theorem q11EdgeS000G008082F04LogH2_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 2 4 = q11EdgeS000G008082F04LogH2 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH2 = N3.frac (3904175045119194777805556137678105341480591673014880518887664436229139506528) (19223427879021844076715299878616475272628170174694772839259976522864323298265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F04LogH3 = N3.frac (151670020924140112817279949224022936744901366549351) (1044088856557965947115345812542680434833709732292957) := rfl
  have hInt19 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1044088856557965947115345812542680434833709732292957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3844685575804368815343059975723295054525634034938954567851995304572864659653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78445916935134405375625 : Int) * (151670020924140112817279949224022936744901366549351 : Int) * (3844685575804368815343059975723295054525634034938954567851995304572864659653 : Int) = (11897893862965192492499232390962057390991527615185190207133826331254969375 : Int) * 3682335609326483357742729 * 1044088856557965947115345812542680434833709732292957 := rfl
  have hBridge23 : ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH3) = N3.frac (11897893862965192492499232390962057390991527615185190207133826331254969375) (3844685575804368815343059975723295054525634034938954567851995304572864659653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3844685575804368815343059975723295054525634034938954567851995304572864659653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19223427879021844076715299878616475272628170174694772839259976522864323298265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3844685575804368815343059975723295054525634034938954567851995304572864659653 + (11897893862965192492499232390962057390991527615185190207133826331254969375 : Int) * 5) * (19223427879021844076715299878616475272628170174694772839259976522864323298265 : Int) = (3904175045119194777805556137678105341480591673014880518887664436229139506528 : Int) * 5 * 3844685575804368815343059975723295054525634034938954567851995304572864659653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH3)) = N3.frac (3904175045119194777805556137678105341480591673014880518887664436229139506528) (19223427879021844076715299878616475272628170174694772839259976522864323298265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19223427879021844076715299878616475272628170174694772839259976522864323298265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19223427879021844076715299878616475272628170174694772839259976522864323298265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3904175045119194777805556137678105341480591673014880518887664436229139506528 : Int) * 19223427879021844076715299878616475272628170174694772839259976522864323298265 = (3904175045119194777805556137678105341480591673014880518887664436229139506528 : Int) * 19223427879021844076715299878616475272628170174694772839259976522864323298265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH3)) = q11EdgeS000G008082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 2 3 q11EdgeS000G008082F04LogH3 q11EdgeS000G008082F04LogH2 q11EdgeS000G008082F04LogH3_exact hBridge32
theorem q11EdgeS000G008082F04LogH1_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 1 5 = q11EdgeS000G008082F04LogH1 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH1 = N3.frac (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679) (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F04LogH2 = N3.frac (3904175045119194777805556137678105341480591673014880518887664436229139506528) (19223427879021844076715299878616475272628170174694772839259976522864323298265) := rfl
  have hInt19 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19223427879021844076715299878616475272628170174694772839259976522864323298265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78445916935134405375625 : Int) * (3904175045119194777805556137678105341480591673014880518887664436229139506528 : Int) * (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) = (61253318257928994565453087010956913914372590851947603204214047030588054760270541921125084595916000 : Int) * 3682335609326483357742729 * 19223427879021844076715299878616475272628170174694772839259976522864323298265 := rfl
  have hBridge23 : ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH2) = N3.frac (61253318257928994565453087010956913914372590851947603204214047030588054760270541921125084595916000) (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 + (61253318257928994565453087010956913914372590851947603204214047030588054760270541921125084595916000 : Int) * 3) * (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) = (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679 : Int) * 3 * 14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH2)) = N3.frac (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679) (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679 : Int) * 14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 = (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679 : Int) * 14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH2)) = q11EdgeS000G008082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 1 4 q11EdgeS000G008082F04LogH2 q11EdgeS000G008082F04LogH1 q11EdgeS000G008082F04LogH2_exact hBridge32
theorem q11EdgeS000G008082F04LogH0_exact : hsum (q11EdgeS000G008082F04LogY ^ 2) 0 6 = q11EdgeS000G008082F04LogH0 := by
  have hBridge1 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt2 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge6 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge8 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F04LogH0 = N3.frac (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348) (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F04LogH1 = N3.frac (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679) (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037) := rfl
  have hInt19 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78445916935134405375625 : Int) * (4780394185740702982152300779930784675071290682641973203626781970446734243023350011733549448236053679 : Int) * (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) = (375002405211814658262596219704753787327298011669525626674056436270844781513277689250869398763013445046039832153393658174375 : Int) * 3682335609326483357742729 * 14157422602448321962760543078759483283470754275370076801267703770248438564789238409437273090920413037 := rfl
  have hBridge23 : ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH1) = N3.frac (375002405211814658262596219704753787327298011669525626674056436270844781513277689250869398763013445046039832153393658174375) (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 + (375002405211814658262596219704753787327298011669525626674056436270844781513277689250869398763013445046039832153393658174375 : Int) * 1) * (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) = (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348 : Int) * 1 * 52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH1)) = N3.frac (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348) (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348 : Int) * 52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 = (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348 : Int) * 52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F04LogY ^ 2) * q11EdgeS000G008082F04LogH1)) = q11EdgeS000G008082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 0 5 q11EdgeS000G008082F04LogH1 q11EdgeS000G008082F04LogH0 q11EdgeS000G008082F04LogH1_exact hBridge32
theorem q11EdgeS000G008082F04LogP0_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F04LogP0 := by
  have hBridge1 : q11EdgeS000G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082F04LogP1_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F04LogP1 := by
  have hBridge1 : q11EdgeS000G008082F04LogP1 = N3.frac (78445916935134405375625) (3682335609326483357742729) := rfl
  have hBridge2 : q11EdgeS000G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt4 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge8 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge10 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78445916935134405375625 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1 * 3682335609326483357742729 := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogP0 * (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78445916935134405375625 : Int) * 3682335609326483357742729 = (78445916935134405375625 : Int) * 3682335609326483357742729 := rfl
  have hBridge19 : (q11EdgeS000G008082F04LogP0 * (q11EdgeS000G008082F04LogY ^ 2)) = q11EdgeS000G008082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 0 q11EdgeS000G008082F04LogP0 q11EdgeS000G008082F04LogP1 q11EdgeS000G008082F04LogP0_exact hBridge19
theorem q11EdgeS000G008082F04LogP2_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F04LogP2 := by
  have hBridge1 : q11EdgeS000G008082F04LogP2 = N3.frac (6153761883794006900088810512223746897344140625) (13559595539713843469030465097956888764074152367441) := rfl
  have hBridge2 : q11EdgeS000G008082F04LogP1 = N3.frac (78445916935134405375625) (3682335609326483357742729) := rfl
  have hBridge3 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt4 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge8 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge10 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge9.trans hBridge8
  have hInt11 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13559595539713843469030465097956888764074152367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78445916935134405375625 : Int) * (78445916935134405375625 : Int) * (13559595539713843469030465097956888764074152367441 : Int) = (6153761883794006900088810512223746897344140625 : Int) * 3682335609326483357742729 * 3682335609326483357742729 := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogP1 * (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (6153761883794006900088810512223746897344140625) (13559595539713843469030465097956888764074152367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13559595539713843469030465097956888764074152367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13559595539713843469030465097956888764074152367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6153761883794006900088810512223746897344140625 : Int) * 13559595539713843469030465097956888764074152367441 = (6153761883794006900088810512223746897344140625 : Int) * 13559595539713843469030465097956888764074152367441 := rfl
  have hBridge19 : (q11EdgeS000G008082F04LogP1 * (q11EdgeS000G008082F04LogY ^ 2)) = q11EdgeS000G008082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 1 q11EdgeS000G008082F04LogP1 q11EdgeS000G008082F04LogP2 q11EdgeS000G008082F04LogP1_exact hBridge19
theorem q11EdgeS000G008082F04LogP3_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F04LogP3 := by
  have hBridge1 : q11EdgeS000G008082F04LogP3 = N3.frac (482737493574700886612681814662389129666277308933491451910595947265625) (49930981503952841757702077606796039669164078375830578803272666293154086489) := rfl
  have hBridge2 : q11EdgeS000G008082F04LogP2 = N3.frac (6153761883794006900088810512223746897344140625) (13559595539713843469030465097956888764074152367441) := rfl
  have hBridge3 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt4 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge8 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge10 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge9.trans hBridge8
  have hInt11 : (13559595539713843469030465097956888764074152367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49930981503952841757702077606796039669164078375830578803272666293154086489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6153761883794006900088810512223746897344140625 : Int) * (78445916935134405375625 : Int) * (49930981503952841757702077606796039669164078375830578803272666293154086489 : Int) = (482737493574700886612681814662389129666277308933491451910595947265625 : Int) * 13559595539713843469030465097956888764074152367441 * 3682335609326483357742729 := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogP2 * (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (482737493574700886612681814662389129666277308933491451910595947265625) (49930981503952841757702077606796039669164078375830578803272666293154086489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49930981503952841757702077606796039669164078375830578803272666293154086489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49930981503952841757702077606796039669164078375830578803272666293154086489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482737493574700886612681814662389129666277308933491451910595947265625 : Int) * 49930981503952841757702077606796039669164078375830578803272666293154086489 = (482737493574700886612681814662389129666277308933491451910595947265625 : Int) * 49930981503952841757702077606796039669164078375830578803272666293154086489 := rfl
  have hBridge19 : (q11EdgeS000G008082F04LogP2 * (q11EdgeS000G008082F04LogY ^ 2)) = q11EdgeS000G008082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 2 q11EdgeS000G008082F04LogP2 q11EdgeS000G008082F04LogP3 q11EdgeS000G008082F04LogP2_exact hBridge19
theorem q11EdgeS000G008082F04LogP4_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F04LogP4 := by
  have hBridge1 : q11EdgeS000G008082F04LogP4 = N3.frac (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625) (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481) := rfl
  have hBridge2 : q11EdgeS000G008082F04LogP3 = N3.frac (482737493574700886612681814662389129666277308933491451910595947265625) (49930981503952841757702077606796039669164078375830578803272666293154086489) := rfl
  have hBridge3 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt4 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge8 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge10 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge9.trans hBridge8
  have hInt11 : (49930981503952841757702077606796039669164078375830578803272666293154086489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482737493574700886612681814662389129666277308933491451910595947265625 : Int) * (78445916935134405375625 : Int) * (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 : Int) = (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625 : Int) * 49930981503952841757702077606796039669164078375830578803272666293154086489 * 3682335609326483357742729 := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogP3 * (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625) (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625 : Int) * 183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 = (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625 : Int) * 183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 := rfl
  have hBridge19 : (q11EdgeS000G008082F04LogP3 * (q11EdgeS000G008082F04LogY ^ 2)) = q11EdgeS000G008082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 3 q11EdgeS000G008082F04LogP3 q11EdgeS000G008082F04LogP4 q11EdgeS000G008082F04LogP3_exact hBridge19
theorem q11EdgeS000G008082F04LogP5_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F04LogP5 := by
  have hBridge1 : q11EdgeS000G008082F04LogP5 = N3.frac (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625) (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649) := rfl
  have hBridge2 : q11EdgeS000G008082F04LogP4 = N3.frac (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625) (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481) := rfl
  have hBridge3 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt4 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge8 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge10 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge9.trans hBridge8
  have hInt11 : (183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37868785322435964482841469847253040767636039090804716708713776812283629403069214019775390625 : Int) * (78445916935134405375625 : Int) * (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 : Int) = (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625 : Int) * 183862631200627557957929130892980302382737068511299698717762386626603098244016083239445105076888481 * 3682335609326483357742729 := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogP4 * (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625) (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625 : Int) * 677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 = (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625 : Int) * 677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 := rfl
  have hBridge19 : (q11EdgeS000G008082F04LogP4 * (q11EdgeS000G008082F04LogY ^ 2)) = q11EdgeS000G008082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 4 q11EdgeS000G008082F04LogP4 q11EdgeS000G008082F04LogP5 q11EdgeS000G008082F04LogP4_exact hBridge19
theorem q11EdgeS000G008082F04LogP6_exact : (q11EdgeS000G008082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F04LogP6 := by
  have hBridge1 : q11EdgeS000G008082F04LogP6 = N3.frac (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625) (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121) := rfl
  have hBridge2 : q11EdgeS000G008082F04LogP5 = N3.frac (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625) (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649) := rfl
  have hBridge3 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hInt4 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge8 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge10 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge9.trans hBridge8
  have hInt11 : (677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2970651587838248629993316668957244640606292515148477289415254317939287068696558593374995552564129161930084228515625 : Int) * (78445916935134405375625 : Int) * (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 : Int) = (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625 : Int) * 677043914094533369012987696423471008516107616579234963443724115304758748816796019159414252399058430719290046840163021604649 * 3682335609326483357742729 := rfl
  have hBridge15 : (q11EdgeS000G008082F04LogP5 * (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625) (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625 : Int) * 2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 = (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625 : Int) * 2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 := rfl
  have hBridge19 : (q11EdgeS000G008082F04LogP5 * (q11EdgeS000G008082F04LogY ^ 2)) = q11EdgeS000G008082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04LogY ^ 2) 5 q11EdgeS000G008082F04LogP5 q11EdgeS000G008082F04LogP6 q11EdgeS000G008082F04LogP5_exact hBridge19
def q11EdgeS000G008082F04LogPositive : QI := ⟨((4249469770439 : Rat) / 1099511627776), ((2124734885251 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F04LogPositive_exact : logPos q11EdgeS000G008082F04LogArgument q11EdgeS000G008082F04LogK = q11EdgeS000G008082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082F04LogArgument q11EdgeS000G008082F04LogK q11EdgeS000G008082F04LogDown q11EdgeS000G008082F04LogUp q11EdgeS000G008082F04LogY q11EdgeS000G008082F04LogH0 q11EdgeS000G008082F04LogP6 q11EdgeS000G008082F04LogPositive
    q11EdgeS000G008082F04LogDown_exact q11EdgeS000G008082F04LogUp_exact q11EdgeS000G008082F04LogY_exact q11EdgeS000G008082F04LogH0_exact q11EdgeS000G008082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04LogDown = N3.frac (819429645251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F04LogUp = N3.frac (204857411313) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G008082F04LogY = N3.frac (-280081982525) (1918941273027) := rfl
  have hBridge7 : q11EdgeS000G008082F04LogH0 = N3.frac (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348) (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973) := rfl
  have hBridge8 : q11EdgeS000G008082F04LogP6 = N3.frac (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625) (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819429645251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819429645250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918941273027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918941273026 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280081982525 : Int) * 1 < (0 : Int) * 1918941273027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280081982524 rfl
  have hBridge16 : q11EdgeS000G008082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082F04LogY) = N3.frac (280081982525) (1918941273027) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280081982525) (1918941273027))
  have hInt18 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280081982525 : Int) * (52507383790490884072262648844312021443067584488270617811840813314737268440406571164525766833490512610431373438845946321732348 : Int) * (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) = (-14706372149241736053899268050822811035464680481037772245446952412900030944292187268797874726169914337708132068210599493850527520263218700 : Int) * 1918941273027 * 52132381385279069414000052624607267655740286476601092185166756878466423658893293475274897434727499165385333606692552663557973 := rfl
  have hBridge22 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0) = N3.frac (-14706372149241736053899268050822811035464680481037772245446952412900030944292187268797874726169914337708132068210599493850527520263218700) (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14706372149241736053899268050822811035464680481037772245446952412900030944292187268797874726169914337708132068210599493850527520263218700 : Int) * (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) = (-29412744298483472107798536101645622070929360962075544490893904825800061888584374537595749452339828675416264136421198987701055040526437400 : Int) * 1 * 100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) = N3.frac (-29412744298483472107798536101645622070929360962075544490893904825800061888584374537595749452339828675416264136421198987701055040526437400) (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4784118079478853380695629898749535790724752370760429889949811470740085505155666799862593567481399986725972340150892661528753584346105068247467012178332118405267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280081982525 : Int) * (233035487702784379786847671507027299511605922924635385510440152039696032857297407190668208559327490411103637879600506520330905914306640625 : Int) * (4784118079478853380695629898749535790724752370760429889949811470740085505155666799862593567481399986725972340150892661528753584346105068247467012178332118405267 : Int) = (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * 1918941273027 * 2493102913948080787368124796954427912399684373835258277784856158669892962832521081465172852260518511300443711049296234158606575566537773200092347121 := rfl
  have hBridge32 : ((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) = N3.frac (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125) (4784118079478853380695629898749535790724752370760429889949811470740085505155666799862593567481399986725972340150892661528753584346105068247467012178332118405267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918941273027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280081982525 : Int) * (-280081982525 : Int) * (3682335609326483357742729 : Int) = (78445916935134405375625 : Int) * 1918941273027 * 1918941273027 := rfl
  have hBridge37 : (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) = N3.frac (78445916935134405375625) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082F04LogY ^ 2) = (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogY) := pow_two q11EdgeS000G008082F04LogY
  have hBridge39 : (q11EdgeS000G008082F04LogY ^ 2) = N3.frac (78445916935134405375625) (3682335609326483357742729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682335609326483357742729 - (78445916935134405375625 : Int) * 1) * (3682335609326483357742729 : Int) = (3603889692391348952367104 : Int) * 1 * 3682335609326483357742729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2)) = N3.frac (3603889692391348952367104) (3682335609326483357742729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4784118079478853380695629898749535790724752370760429889949811470740085505155666799862593567481399986725972340150892661528753584346105068247467012178332118405267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682335609326483357742729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4682200555035904515307287881691315157463889844848399056160374330251669232064511928827704848765606476095310289129669480697385805024265197563253398755938918203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603889692391348952367104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * 3682335609326483357742729 * (4682200555035904515307287881691315157463889844848399056160374330251669232064511928827704848765606476095310289129669480697385805024265197563253398755938918203392 : Int) = (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * 4784118079478853380695629898749535790724752370760429889949811470740085505155666799862593567481399986725972340150892661528753584346105068247467012178332118405267 * (3603889692391348952367104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))) = N3.frac (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125) (4682200555035904515307287881691315157463889844848399056160374330251669232064511928827704848765606476095310289129669480697385805024265197563253398755938918203392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4682200555035904515307287881691315157463889844848399056160374330251669232064511928827704848765606476095310289129669480697385805024265197563253398755938918203392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * (2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 : Int) = (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * 1 * 4682200555035904515307287881691315157463889844848399056160374330251669232064511928827704848765606476095310289129669480697385805024265197563253398755938918203392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2)))) = N3.frac (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125) (2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G008082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G008082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204857411313 : Int) * 1099511627776 - (819429645251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082F04LogUp - q11EdgeS000G008082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819429645251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819429645251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819429645251 : Int) = (1 : Int) * 1099511627776 * (819429645251 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082F04LogUp - q11EdgeS000G008082F04LogDown) / q11EdgeS000G008082F04LogDown) = N3.frac (1) (819429645251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25752103052697474834190083349302233366051394146666194808882058816384180776354815608552376668210835618524206590213182143835621927633458586597893693157664050118656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29412744298483472107798536101645622070929360962075544490893904825800061888584374537595749452339828675416264136421198987701055040526437400 : Int) * 2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 - (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * 100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271) * (25752103052697474834190083349302233366051394146666194808882058816384180776354815608552376668210835618524206590213182143835621927633458586597893693157664050118656 : Int) = (-7571449000878459671704785402662701609852011930058443579623646451108447860896544838842381207036879483750367367641044918851875919907215063674635605078751332665775 : Int) * 100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 * 2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) = N3.frac (-7571449000878459671704785402662701609852011930058443579623646451108447860896544838842381207036879483750367367641044918851875919907215063674635605078751332665775) (25752103052697474834190083349302233366051394146666194808882058816384180776354815608552376668210835618524206590213182143835621927633458586597893693157664050118656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25752103052697474834190083349302233366051394146666194808882058816384180776354815608552376668210835618524206590213182143835621927633458586597893693157664050118656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12279559637402284066290895151759258921647736619313332943383244903747644794633300594593227705102365311872580809694853851239977802101830762194582792834121728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7571449000878459671704785402662701609852011930058443579623646451108447860896544838842381207036879483750367367641044918851875919907215063674635605078751332665775 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 25752103052697474834190083349302233366051394146666194808882058816384180776354815608552376668210835618524206590213182143835621927633458586597893693157664050118656) * (12279559637402284066290895151759258921647736619313332943383244903747644794633300594593227705102365311872580809694853851239977802101830762194582792834121728000000000000000000000 : Int) = (47458904622039810489092399863095716711110558565206226507613722068575539575742797487185651985180372654144085588484297041164552313488893800134726020831989239669237968727230728581 : Int) * 25752103052697474834190083349302233366051394146666194808882058816384180776354815608552376668210835618524206590213182143835621927633458586597893693157664050118656 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogK : Rat) * L2.lo)) = N3.frac (47458904622039810489092399863095716711110558565206226507613722068575539575742797487185651985180372654144085588484297041164552313488893800134726020831989239669237968727230728581) (12279559637402284066290895151759258921647736619313332943383244903747644794633300594593227705102365311872580809694853851239977802101830762194582792834121728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29412744298483472107798536101645622070929360962075544490893904825800061888584374537595749452339828675416264136421198987701055040526437400 : Int) * 2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 + (65269041394476107053302832755868160516507551139264224936531736868640487381049398219504542532786617595074834170558197121208469347508251667022705078125 : Int) * 100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271) * (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 : Int) = (-2523816333147513587008770349163346429740970799565092484853277834168249883262151372153098148735926516009687260183132855699865194413542912676484689468083940315675 : Int) * 100038978301396495218959159879708862741222387315498572285862477650645367739472607791396724632172843887268612084221692335208176339835694271 * 2341100277517952257653643940845657578731944922424199528080187165125834616032255964413852424382803238047655144564834740348692902512132598781626699377969459101696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) = N3.frac (-2523816333147513587008770349163346429740970799565092484853277834168249883262151372153098148735926516009687260183132855699865194413542912676484689468083940315675) (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819429645251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2523816333147513587008770349163346429740970799565092484853277834168249883262151372153098148735926516009687260183132855699865194413542912676484689468083940315675 : Int) * 819429645251 + (1 : Int) * 8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552) * (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 : Int) = (-2523816333137037966068464024973615078558513263943609133945346732255199154310366466577846563547309160490742955569582965879362823275872988428557337662341627204123 : Int) * 8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 * 819429645251 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogUp - q11EdgeS000G008082F04LogDown) / q11EdgeS000G008082F04LogDown)) = N3.frac (-2523816333137037966068464024973615078558513263943609133945346732255199154310366466577846563547309160490742955569582965879362823275872988428557337662341627204123) (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4093186545800761355430298383919752973882578873104444314461081634582548264877766864864409235034121770624193603231617950413325934033943587398194264278040576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2523816333137037966068464024973615078558513263943609133945346732255199154310366466577846563547309160490742955569582965879362823275872988428557337662341627204123 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552) * (4093186545800761355430298383919752973882578873104444314461081634582548264877766864864409235034121770624193603231617950413325934033943587398194264278040576000000000000000000000 : Int) = (15819634874246498492634298086762261345437454025660005873184052639449465678400500143027863666705778403014028889497531500402650181922711658794421874316116190039923208038202184233 : Int) * 8584034350899158278063361116434077788683798048888731602960686272128060258784938536184125556070278539508068863404394047945207309211152862199297897719221350039552 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogUp - q11EdgeS000G008082F04LogDown) / q11EdgeS000G008082F04LogDown)) + ((q11EdgeS000G008082F04LogK : Rat) * L2.hi)) = N3.frac (15819634874246498492634298086762261345437454025660005873184052639449465678400500143027863666705778403014028889497531500402650181922711658794421874316116190039923208038202184233) (4093186545800761355430298383919752973882578873104444314461081634582548264877766864864409235034121770624193603231617950413325934033943587398194264278040576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12279559637402284066290895151759258921647736619313332943383244903747644794633300594593227705102365311872580809694853851239977802101830762194582792834121728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249469770439 : Int) * 12279559637402284066290895151759258921647736619313332943383244903747644794633300594593227705102365311872580809694853851239977802101830762194582792834121728000000000000000000000 ≤ (47458904622039810489092399863095716711110558565206226507613722068575539575742797487185651985180372654144085588484297041164552313488893800134726020831989239669237968727230728581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1027926861105587600414954759365373433114267786149303926124640305186532552453174752114255085148402844964979477533866677357723159084874754569021030498432236781241318821756665856 rfl
  have hInt115 : (47458904622039810489092399863095716711110558565206226507613722068575539575742797487185651985180372654144085588484297041164552313488893800134726020831989239669237968727230728581 : Int) * 1099511627776 < ((4249469770439 : Int)+1) * 12279559637402284066290895151759258921647736619313332943383244903747644794633300594593227705102365311872580809694853851239977802101830762194582792834121728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11251632776296696465875940392393885488533468833164029017258604598561112242180125842478972619953962466907601332160987173882254643016956007625561762335689491218758681178243334143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogK : Rat) * L2.lo))) = N3.frac (4249469770439) 1099511627776 := root129_rdn_cert (4249469770439 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4093186545800761355430298383919752973882578873104444314461081634582548264877766864864409235034121770624193603231617950413325934033943587398194264278040576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249469770502 : Int)-1) * 4093186545800761355430298383919752973882578873104444314461081634582548264877766864864409235034121770624193603231617950413325934033943587398194264278040576000000000000000000000 < (15819634874246498492634298086762261345437454025660005873184052639449465678400500143027863666705778403014028889497531500402650181922711658794421874316116190039923208038202184233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3002336773207672045752590723244215737422947990251096439823920461698318260343805020083938044620894212464707051725345958809503899962684854754169952457476320123571178624472055807 rfl
  have hInt119 : (15819634874246498492634298086762261345437454025660005873184052639449465678400500143027863666705778403014028889497531500402650181922711658794421874316116190039923208038202184233 : Int) * 1099511627776 ≤ (4249469770502 : Int) * 4093186545800761355430298383919752973882578873104444314461081634582548264877766864864409235034121770624193603231617950413325934033943587398194264278040576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1090849772593089309677707660675537236459630882853347874637161172884230004533961844780471190413227558159486551506271991603822034071258732644024311820564255876428821375527944192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogUp - q11EdgeS000G008082F04LogDown) / q11EdgeS000G008082F04LogDown)) + ((q11EdgeS000G008082F04LogK : Rat) * L2.hi))) = N3.frac (4249469770502) 1099511627776 := root129_rup_cert (4249469770502 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082F04LogPositive.lo = N3.frac (4249469770439) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G008082F04LogPositive.hi = N3.frac (2124734885251) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249469770439 : Int) * 1099511627776 = (4249469770439 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogK : Rat) * L2.lo))) = q11EdgeS000G008082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249469770502 : Int) * 549755813888 = (2124734885251 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082F04LogY * q11EdgeS000G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F04LogY) * q11EdgeS000G008082F04LogP6) / ((1 : Rat) - (q11EdgeS000G008082F04LogY ^ 2))))) + ((q11EdgeS000G008082F04LogUp - q11EdgeS000G008082F04LogDown) / q11EdgeS000G008082F04LogDown)) + ((q11EdgeS000G008082F04LogK : Rat) * L2.hi))) = q11EdgeS000G008082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082F04LogValue : QI := ⟨((4249469770439 : Rat) / 1099511627776), ((2124734885251 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F04LogValue_exact : logI q11EdgeS000G008082F04LogArgument = q11EdgeS000G008082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082F04LogArgument q11EdgeS000G008082F04LogK q11EdgeS000G008082F04LogPositive q11EdgeS000G008082F04LogValue q11EdgeS000G008082F04LogK_exact q11EdgeS000G008082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04LogArgument = N3.frac (1192528441381956259495339985538825663284511641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (1192528441381956259495339985538825663284511641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192528441381956259495339985538825663284511640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F04LogPositive.lo = N3.frac (4249469770439) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082F04LogPositive.hi = N3.frac (2124734885251) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082F04LogValue.lo = N3.frac (4249469770439) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082F04LogValue.hi = N3.frac (2124734885251) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249469770439 : Int) * 1099511627776 = (4249469770439 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082F04LogPositive.lo = q11EdgeS000G008082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124734885251 : Int) * 549755813888 = (2124734885251 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082F04LogPositive.hi = q11EdgeS000G008082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082F04AtanMagnitude : Rat := ((150798796593934485601 : Rat) / 325975550000000000)
def q11EdgeS000G008082F04AtanReduced : Rat := ((325975550000000000 : Rat) / 150798796593934485601)
def q11EdgeS000G008082F04AtanRatio : Rat := ((325975550000000000 : Rat) / 150798796593934485601)
def q11EdgeS000G008082F04AtanDown : Rat := ((2376769017 : Rat) / 1099511627776)
def q11EdgeS000G008082F04AtanUp : Rat := ((1188384509 : Rat) / 549755813888)
def q11EdgeS000G008082F04AtanIndex : Nat := 0
theorem q11EdgeS000G008082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082F04AtanArgument = q11EdgeS000G008082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082F04AtanArgument = N3.frac (150798796593934485601) (325975550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (325975550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325975549999999999 rfl
  have hInt5 : (0 : Int) * 325975550000000000 ≤ (150798796593934485601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150798796593934485601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082F04AtanMagnitude = N3.frac (150798796593934485601) (325975550000000000) := rfl
  have hInt8 : (325975550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (325975550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (150798796593934485601 : Int) * 325975550000000000 = (150798796593934485601 : Int) * 325975550000000000 := rfl
  have hBridge11 : q11EdgeS000G008082F04AtanArgument = q11EdgeS000G008082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082F04AtanMagnitude = q11EdgeS000G008082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G008082F04AtanMagnitude = N3.frac (150798796593934485601) (325975550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (325975550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325975549999999999 rfl
  have hInt5 : (1 : Int) * 325975550000000000 < (150798796593934485601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150472821043934485600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (325975550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 325975550000000000 * (150798796593934485601 : Int) = (325975550000000000 : Int) * 1 * (150798796593934485601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082F04AtanMagnitude) = N3.frac (325975550000000000) (150798796593934485601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082F04AtanReduced = N3.frac (325975550000000000) (150798796593934485601) := rfl
  have hInt14 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (325975550000000000 : Int) * 150798796593934485601 = (325975550000000000 : Int) * 150798796593934485601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082F04AtanMagnitude) = q11EdgeS000G008082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082F04AtanIndex_exact : atIdx q11EdgeS000G008082F04AtanReduced = q11EdgeS000G008082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G008082F04AtanReduced = N3.frac (325975550000000000) (150798796593934485601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (150798796593934485601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150798796593934485600 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (325975550000000000 : Int) * 8 < (1 : Int) * 150798796593934485601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148190992193934485600 rfl
  have hBridge13 : q11EdgeS000G008082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082F04AtanIndex]
theorem q11EdgeS000G008082F04AtanRatio_exact : (q11EdgeS000G008082F04AtanReduced - (q11EdgeS000G008082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082F04AtanReduced * ((q11EdgeS000G008082F04AtanIndex : Rat) / 4)) = q11EdgeS000G008082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G008082F04AtanReduced = N3.frac (325975550000000000) (150798796593934485601) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((325975550000000000 : Int) * 1 - (0 : Int) * 150798796593934485601) * (150798796593934485601 : Int) = (325975550000000000 : Int) * 150798796593934485601 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082F04AtanReduced - ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (325975550000000000) (150798796593934485601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (325975550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 150798796593934485601 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082F04AtanReduced * ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082F04AtanReduced * ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (325975550000000000 : Int) * 1 * (150798796593934485601 : Int) = (325975550000000000 : Int) * 150798796593934485601 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F04AtanReduced - ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F04AtanReduced * ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (325975550000000000) (150798796593934485601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082F04AtanRatio = N3.frac (325975550000000000) (150798796593934485601) := rfl
  have hInt35 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (150798796593934485601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (325975550000000000 : Int) * 150798796593934485601 = (325975550000000000 : Int) * 150798796593934485601 := rfl
  have hBridge38 : ((q11EdgeS000G008082F04AtanReduced - ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F04AtanReduced * ((q11EdgeS000G008082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082F04AtanDown_exact : rdn q11EdgeS000G008082F04AtanRatio = q11EdgeS000G008082F04AtanDown := by
  have hBridge1 : q11EdgeS000G008082F04AtanRatio = N3.frac (325975550000000000) (150798796593934485601) := rfl
  have hInt2 : 0 < (150798796593934485601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2376769017 : Int) * 150798796593934485601 ≤ (325975550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50328261295710575783 rfl
  have hInt4 : (325975550000000000 : Int) * 1099511627776 < ((2376769017 : Int)+1) * 150798796593934485601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100470535298223909817 rfl
  have hBridge5 : (rdn q11EdgeS000G008082F04AtanRatio) = N3.frac (2376769017) 1099511627776 := root129_rdn_cert (2376769017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2376769017 : Int) * 1099511627776 = (2376769017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082F04AtanRatio) = q11EdgeS000G008082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082F04AtanUp_exact : rup q11EdgeS000G008082F04AtanRatio = q11EdgeS000G008082F04AtanUp := by
  have hBridge1 : q11EdgeS000G008082F04AtanRatio = N3.frac (325975550000000000) (150798796593934485601) := rfl
  have hInt2 : 0 < (150798796593934485601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2376769018 : Int)-1) * 150798796593934485601 < (325975550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50328261295710575782 rfl
  have hInt4 : (325975550000000000 : Int) * 1099511627776 ≤ (2376769018 : Int) * 150798796593934485601 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100470535298223909818 rfl
  have hBridge5 : (rup q11EdgeS000G008082F04AtanRatio) = N3.frac (2376769018) 1099511627776 := root129_rup_cert (2376769018 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F04AtanUp = N3.frac (1188384509) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2376769018 : Int) * 549755813888 = (1188384509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082F04AtanRatio) = q11EdgeS000G008082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082F04AtanH0 : Rat := ((142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G008082F04AtanH1 : Rat := ((117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G008082F04AtanH2 : Rat := ((19435252843692289822175943079749726104969317233471576558707574727746462251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G008082F04AtanH3 : Rat := ((16076459582755253666259379337578077094273042925991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G008082F04AtanH4 : Rat := ((13298133174482279381451335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F04AtanP1 : Rat := ((5649030960171146289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082F04AtanP2 : Rat := ((31911550788972142970529505932238471521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082F04AtanP3 : Rat := ((180269338393977605711835150998502349030513390023851335569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082F04AtanP4 : Rat := ((1018347073757148600499444093573500472779244446533646447534021993810328053441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082F04AtanP5 : Rat := ((5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082F04AtanP6 : Rat := ((32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082F04AtanH6_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 6 0 = q11EdgeS000G008082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082F04AtanH5_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 5 1 = q11EdgeS000G008082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5649030960171146289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH6)) = q11EdgeS000G008082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F04AtanDown ^ 2) 5 0 q11EdgeS000G008082F04AtanH6 q11EdgeS000G008082F04AtanH5 q11EdgeS000G008082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5548dc172b72ae4b : q11EdgeS000G008082F04AtanH4 = N3.frac (13298133174482279381451335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanH4_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 4 2 = q11EdgeS000G008082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH4 = N3.frac (13298133174482279381451335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5548dc172b72ae4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5649030960171146289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5649030960171146289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH5) = N3.frac (-5649030960171146289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5649030960171146289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298133174482279381451335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH5)) = N3.frac (13298133174482279381451335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298133174482279381451335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298133174482279381451335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH5)) = q11EdgeS000G008082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F04AtanDown ^ 2) 4 1 q11EdgeS000G008082F04AtanH5 q11EdgeS000G008082F04AtanH4 q11EdgeS000G008082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f7dec1b3aadcd35 : q11EdgeS000G008082F04AtanH3 = N3.frac (16076459582755253666259379337578077094273042925991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanH3_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 3 3 = q11EdgeS000G008082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH3 = N3.frac (16076459582755253666259379337578077094273042925991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f7dec1b3aadcd35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F04AtanH4 = N3.frac (13298133174482279381451335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5548dc172b72ae4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5649030960171146289 : Int) * (13298133174482279381451335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8346840668347711593403185862303134602149535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH4) = N3.frac (-8346840668347711593403185862303134602149535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8346840668347711593403185862303134602149535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076459582755253666259379337578077094273042925991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH4)) = N3.frac (16076459582755253666259379337578077094273042925991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076459582755253666259379337578077094273042925991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076459582755253666259379337578077094273042925991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH4)) = q11EdgeS000G008082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F04AtanDown ^ 2) 3 2 q11EdgeS000G008082F04AtanH4 q11EdgeS000G008082F04AtanH3 q11EdgeS000G008082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_950b35b14cf3dab1 : q11EdgeS000G008082F04AtanH2 = N3.frac (19435252843692289822175943079749726104969317233471576558707574727746462251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanH2_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 2 4 = q11EdgeS000G008082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH2 = N3.frac (19435252843692289822175943079749726104969317233471576558707574727746462251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_950b35b14cf3dab1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F04AtanH3 = N3.frac (16076459582755253666259379337578077094273042925991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f7dec1b3aadcd35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5649030960171146289 : Int) * (16076459582755253666259379337578077094273042925991 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-12973773987560648065885684475513826601126432046396126018697294471057 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH3) = N3.frac (-12973773987560648065885684475513826601126432046396126018697294471057) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-12973773987560648065885684475513826601126432046396126018697294471057 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19435252843692289822175943079749726104969317233471576558707574727746462251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH3)) = N3.frac (19435252843692289822175943079749726104969317233471576558707574727746462251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19435252843692289822175943079749726104969317233471576558707574727746462251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19435252843692289822175943079749726104969317233471576558707574727746462251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH3)) = q11EdgeS000G008082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F04AtanDown ^ 2) 2 3 q11EdgeS000G008082F04AtanH3 q11EdgeS000G008082F04AtanH2 q11EdgeS000G008082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_433b633459a9421b : q11EdgeS000G008082F04AtanH1 = N3.frac (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanH1_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 1 5 = q11EdgeS000G008082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH1 = N3.frac (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_433b633459a9421b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F04AtanH2 = N3.frac (19435252843692289822175943079749726104969317233471576558707574727746462251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_950b35b14cf3dab1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5649030960171146289 : Int) * (19435252843692289822175943079749726104969317233471576558707574727746462251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-109790345032772057318739429485681834381666279573574407363521754138555528337214283307137236539 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH2) = N3.frac (-109790345032772057318739429485681834381666279573574407363521754138555528337214283307137236539) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-109790345032772057318739429485681834381666279573574407363521754138555528337214283307137236539 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH2)) = N3.frac (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH2)) = q11EdgeS000G008082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F04AtanDown ^ 2) 1 4 q11EdgeS000G008082F04AtanH2 q11EdgeS000G008082F04AtanH1 q11EdgeS000G008082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3de204569b3aa96c : q11EdgeS000G008082F04AtanH0 = N3.frac (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanH0_exact : hsum (-q11EdgeS000G008082F04AtanDown ^ 2) 0 6 = q11EdgeS000G008082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge8 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (-5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F04AtanH0 = N3.frac (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3de204569b3aa96c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F04AtanH1 = N3.frac (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_433b633459a9421b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5649030960171146289 : Int) * (117478957604614956215554237621036909257645603730777181623865197864959669251350218608412993369802063 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-221214089559034471390109500303541279848738429178175864603481549108828864401025325749576371388818403651164569248998069 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH1) = N3.frac (-221214089559034471390109500303541279848738429178175864603481549108828864401025325749576371388818403651164569248998069) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-221214089559034471390109500303541279848738429178175864603481549108828864401025325749576371388818403651164569248998069 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH1)) = N3.frac (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F04AtanDown ^ 2)) * q11EdgeS000G008082F04AtanH1)) = q11EdgeS000G008082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F04AtanDown ^ 2) 0 5 q11EdgeS000G008082F04AtanH1 q11EdgeS000G008082F04AtanH0 q11EdgeS000G008082F04AtanH1_exact hBridge33
theorem q11EdgeS000G008082F04AtanP0_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad3a5f3faca50f57 : q11EdgeS000G008082F04AtanP1 = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanP1_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP1 = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad3a5f3faca50f57
  have hBridge2 : q11EdgeS000G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge10 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5649030960171146289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04AtanP0 * (q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5649030960171146289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5649030960171146289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F04AtanP0 * (q11EdgeS000G008082F04AtanDown ^ 2)) = q11EdgeS000G008082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04AtanDown ^ 2) 0 q11EdgeS000G008082F04AtanP0 q11EdgeS000G008082F04AtanP1 q11EdgeS000G008082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d73704dab8d2a0b : q11EdgeS000G008082F04AtanP2 = N3.frac (31911550788972142970529505932238471521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanP2_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP2 = N3.frac (31911550788972142970529505932238471521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d73704dab8d2a0b
  have hBridge2 : q11EdgeS000G008082F04AtanP1 = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad3a5f3faca50f57
  have hBridge3 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge10 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5649030960171146289 : Int) * (5649030960171146289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31911550788972142970529505932238471521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04AtanP1 * (q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (31911550788972142970529505932238471521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31911550788972142970529505932238471521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31911550788972142970529505932238471521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F04AtanP1 * (q11EdgeS000G008082F04AtanDown ^ 2)) = q11EdgeS000G008082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04AtanDown ^ 2) 1 q11EdgeS000G008082F04AtanP1 q11EdgeS000G008082F04AtanP2 q11EdgeS000G008082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8359321ce660bea4 : q11EdgeS000G008082F04AtanP3 = N3.frac (180269338393977605711835150998502349030513390023851335569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanP3_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP3 = N3.frac (180269338393977605711835150998502349030513390023851335569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8359321ce660bea4
  have hBridge2 : q11EdgeS000G008082F04AtanP2 = N3.frac (31911550788972142970529505932238471521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d73704dab8d2a0b
  have hBridge3 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge10 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31911550788972142970529505932238471521 : Int) * (5649030960171146289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (180269338393977605711835150998502349030513390023851335569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04AtanP2 * (q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (180269338393977605711835150998502349030513390023851335569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180269338393977605711835150998502349030513390023851335569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (180269338393977605711835150998502349030513390023851335569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F04AtanP2 * (q11EdgeS000G008082F04AtanDown ^ 2)) = q11EdgeS000G008082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04AtanDown ^ 2) 2 q11EdgeS000G008082F04AtanP2 q11EdgeS000G008082F04AtanP3 q11EdgeS000G008082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d33a609b69e0022 : q11EdgeS000G008082F04AtanP4 = N3.frac (1018347073757148600499444093573500472779244446533646447534021993810328053441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanP4_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP4 = N3.frac (1018347073757148600499444093573500472779244446533646447534021993810328053441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d33a609b69e0022
  have hBridge2 : q11EdgeS000G008082F04AtanP3 = N3.frac (180269338393977605711835150998502349030513390023851335569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8359321ce660bea4
  have hBridge3 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge10 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180269338393977605711835150998502349030513390023851335569 : Int) * (5649030960171146289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1018347073757148600499444093573500472779244446533646447534021993810328053441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04AtanP3 * (q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (1018347073757148600499444093573500472779244446533646447534021993810328053441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1018347073757148600499444093573500472779244446533646447534021993810328053441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1018347073757148600499444093573500472779244446533646447534021993810328053441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F04AtanP3 * (q11EdgeS000G008082F04AtanDown ^ 2)) = q11EdgeS000G008082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04AtanDown ^ 2) 3 q11EdgeS000G008082F04AtanP3 q11EdgeS000G008082F04AtanP4 q11EdgeS000G008082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0b6cc37faf5853f4 : q11EdgeS000G008082F04AtanP5 = N3.frac (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanP5_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP5 = N3.frac (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b6cc37faf5853f4
  have hBridge2 : q11EdgeS000G008082F04AtanP4 = N3.frac (1018347073757148600499444093573500472779244446533646447534021993810328053441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d33a609b69e0022
  have hBridge3 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge10 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1018347073757148600499444093573500472779244446533646447534021993810328053441 : Int) * (5649030960171146289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04AtanP4 * (q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F04AtanP4 * (q11EdgeS000G008082F04AtanDown ^ 2)) = q11EdgeS000G008082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04AtanDown ^ 2) 4 q11EdgeS000G008082F04AtanP4 q11EdgeS000G008082F04AtanP5 q11EdgeS000G008082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75939bad90fa82c7 : q11EdgeS000G008082F04AtanP6 = N3.frac (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanP6_exact : (q11EdgeS000G008082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G008082F04AtanP6 = N3.frac (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75939bad90fa82c7
  have hBridge2 : q11EdgeS000G008082F04AtanP5 = N3.frac (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b6cc37faf5853f4
  have hBridge3 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2376769017 : Int) * (2376769017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5649030960171146289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F04AtanDown ^ 2) = (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanDown) := pow_two q11EdgeS000G008082F04AtanDown
  have hBridge10 : (q11EdgeS000G008082F04AtanDown ^ 2) = N3.frac (5649030960171146289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5752674147853822288129576417582864609482662478532546667061798399488952607129762149579020830449 : Int) * (5649030960171146289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F04AtanP5 * (q11EdgeS000G008082F04AtanDown ^ 2)) = N3.frac (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F04AtanP5 * (q11EdgeS000G008082F04AtanDown ^ 2)) = q11EdgeS000G008082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F04AtanDown ^ 2) 5 q11EdgeS000G008082F04AtanP5 q11EdgeS000G008082F04AtanP6 q11EdgeS000G008082F04AtanP5_exact hBridge19
def q11EdgeS000G008082F04AtanSeries : QI := ⟨((5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Rat) / (715 * 2 ^ 520)), ((5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G008082F04AtanShifted : QI := ⟨((5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Rat) / (715 * 2 ^ 520)), ((5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G008082F04AtanPositive : QI := ⟨((73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989 : Rat) / (13637542724609375 * 2 ^ 520)), ((73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G008082F04AtanValue : QI := ⟨((862366030431 : Rat) / 549755813888), ((26948938451 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_8f7c5c0e1b43e388 : q11EdgeS000G008082F04AtanSeries.lo = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdffce53261a4f90 : q11EdgeS000G008082F04AtanSeries.hi = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanSeries_exact : atser q11EdgeS000G008082F04AtanRatio = q11EdgeS000G008082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082F04AtanRatio q11EdgeS000G008082F04AtanDown q11EdgeS000G008082F04AtanUp q11EdgeS000G008082F04AtanH0 q11EdgeS000G008082F04AtanP6 q11EdgeS000G008082F04AtanSeries
    q11EdgeS000G008082F04AtanDown_exact q11EdgeS000G008082F04AtanUp_exact q11EdgeS000G008082F04AtanH0_exact q11EdgeS000G008082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04AtanDown = N3.frac (2376769017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F04AtanUp = N3.frac (1188384509) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082F04AtanH0 = N3.frac (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3de204569b3aa96c
  have hBridge7 : q11EdgeS000G008082F04AtanP6 = N3.frac (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75939bad90fa82c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2376769017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376769017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (2376769017 : Int) * (142023522080690413396604164350665349546853969867178115029821661128186510382061864679304744854036191910571023293931863137611 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (337557106966600348529970510841837326138437505403760549023342155204946963273433472547018158670163408329711242943002536414558232198387 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanH0) = N3.frac (337557106966600348529970510841837326138437505403760549023342155204946963273433472547018158670163408329711242943002536414558232198387) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2376769017 : Int) * (32497034365002408492213436673690356299467091552363083382917298919778486785387416855615173371044424028425044553761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) = N3.frac (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) / (13 : Rat)) = N3.frac (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((337557106966600348529970510841837326138437505403760549023342155204946963273433472547018158670163408329711242943002536414558232198387 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanH0) - ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) / (13 : Rat))) = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((337557106966600348529970510841837326138437505403760549023342155204946963273433472547018158670163408329711242943002536414558232198387 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (77237944423121993634670582037118777904264156812759009719105383145857075894652740724089706543381831961370973202223735622937 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (5305059528682424914823757886115459786259292649840968823046073033039658765599657257456843731470036100929418230418738803776243514515645034123979563907919056991 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanH0) + ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) / (13 : Rat))) = N3.frac (5305059528682424914823757886115459786259292649840968823046073033039658765599657257456843731470036100929418230418738803776243514515645034123979563907919056991) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1188384509 : Int) * 1099511627776 - (2376769017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082F04AtanUp - q11EdgeS000G008082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((5305059528682424914823757886115459786259292649840968823046073033039658765599657257456843731470036100929418230418738803776243514515645034123979563907919056991 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanH0) + ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F04AtanUp - q11EdgeS000G008082F04AtanDown)) = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082F04AtanSeries.lo = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f7c5c0e1b43e388
  have hBridge52 : q11EdgeS000G008082F04AtanSeries.hi = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdffce53261a4f90
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanH0) - ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) / (13 : Rat))) = q11EdgeS000G008082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanH0) + ((q11EdgeS000G008082F04AtanDown * q11EdgeS000G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F04AtanUp - q11EdgeS000G008082F04AtanDown)) = q11EdgeS000G008082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a74fdd1d57ee04f2 : q11EdgeS000G008082F04AtanShifted.lo = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08353525b4027721 : q11EdgeS000G008082F04AtanShifted.hi = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanShifted_exact : atanS q11EdgeS000G008082F04AtanReduced = q11EdgeS000G008082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082F04AtanReduced q11EdgeS000G008082F04AtanRatio q11EdgeS000G008082F04AtanIndex q11EdgeS000G008082F04AtanSeries q11EdgeS000G008082F04AtanShifted
    q11EdgeS000G008082F04AtanIndex_exact q11EdgeS000G008082F04AtanRatio_exact q11EdgeS000G008082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04AtanSeries.lo = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f7c5c0e1b43e388
  have hBridge5 : q11EdgeS000G008082F04AtanSeries.hi = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdffce53261a4f90
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082F04AtanSeries.lo) = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082F04AtanSeries.hi) = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082F04AtanShifted.lo = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a74fdd1d57ee04f2
  have hBridge17 : q11EdgeS000G008082F04AtanShifted.hi = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08353525b4027721
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082F04AtanSeries.lo) = q11EdgeS000G008082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082F04AtanSeries.hi) = q11EdgeS000G008082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8fb2c1173806fd47 : q11EdgeS000G008082F04AtanPositive.lo = N3.frac (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25070e88719ecdb6 : q11EdgeS000G008082F04AtanPositive.hi = N3.frac (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F04AtanPositive_exact : atanP q11EdgeS000G008082F04AtanMagnitude = q11EdgeS000G008082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082F04AtanMagnitude q11EdgeS000G008082F04AtanReduced q11EdgeS000G008082F04AtanShifted q11EdgeS000G008082F04AtanPositive
    q11EdgeS000G008082F04AtanReduced_exact q11EdgeS000G008082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04AtanMagnitude = N3.frac (150798796593934485601) (325975550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (325975550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325975549999999999 rfl
  have hInt7 : (1 : Int) * 325975550000000000 < (150798796593934485601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150472821043934485600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082F04AtanShifted.lo = N3.frac (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a74fdd1d57ee04f2
  have hBridge24 : q11EdgeS000G008082F04AtanShifted.hi = N3.frac (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08353525b4027721
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (5305059530914475128299692331553301805561406558451216495051527405903955991731798050712976149856054964619814989798015059528049249885890336734670687901916532831 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F04AtanShifted.hi) = N3.frac (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (5305059528682424914823757886115451290085406106421669009282048949974089296542407853965774629877890056651069818617259153908523742514129283316927319297000533921 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F04AtanShifted.lo) = N3.frac (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082F04AtanPositive.lo = N3.frac (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fb2c1173806fd47
  have hBridge46 : q11EdgeS000G008082F04AtanPositive.hi = N3.frac (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25070e88719ecdb6
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F04AtanShifted.hi) = q11EdgeS000G008082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F04AtanShifted.lo) = q11EdgeS000G008082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082F04AtanValue_exact : atanI q11EdgeS000G008082F04AtanArgument = q11EdgeS000G008082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082F04AtanArgument q11EdgeS000G008082F04AtanMagnitude q11EdgeS000G008082F04AtanPositive q11EdgeS000G008082F04AtanValue
    q11EdgeS000G008082F04AtanMagnitude_exact q11EdgeS000G008082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04AtanArgument = N3.frac (150798796593934485601) (325975550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (325975550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325975549999999999 rfl
  have hInt7 : (0 : Int) * 325975550000000000 ≤ (150798796593934485601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150798796593934485601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F04AtanPositive.lo = N3.frac (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fb2c1173806fd47
  have hBridge10 : q11EdgeS000G008082F04AtanPositive.hi = N3.frac (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25070e88719ecdb6
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1724732060862 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39264791319174719382373434541586308735143463747950611397336871220587917185620568550974091498898097006765016948767496055629799268305199978023932987747546549843059503964094464 rfl
  have hInt13 : (73426982205156092675633044440386945485306391885494780641722042199742972002539460295317603945266674989958835193276170129471048626235546937222468117221850651070015144932624989 : Int) * 1099511627776 < ((1724732060862 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7544694373740109358815178123048359141554517510465215092274195343186796102966277583856670821362332440492662634256612959802007500300961142638664956780530250156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G008082F04AtanPositive.lo) = N3.frac (1724732060862) 1099511627776 := root129_rdn_cert (1724732060862 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1724732060864 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39264791576512588430244445816029696497830340505645792902697754065674622949318703650804920291651493536970540484536854696792422067717825085300976954891800018188546876477800447 rfl
  have hInt17 : (73426982205198665655097513592130287224598653927166295874983886721359641182732064238761691163747766968053657514764800537236273896773572470653694827010257204333202097057609123 : Int) * 1099511627776 ≤ (1724732060864 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7544694116402240310944166848604971378867640752770033586913312498100090339268142484025842028608935910287139098487254318639384700888336035361620989636276781811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G008082F04AtanPositive.hi) = N3.frac (1724732060864) 1099511627776 := root129_rup_cert (1724732060864 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082F04AtanValue.lo = N3.frac (862366030431) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G008082F04AtanValue.hi = N3.frac (26948938451) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724732060862 : Int) * 549755813888 = (862366030431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082F04AtanPositive.lo) = q11EdgeS000G008082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724732060864 : Int) * 17179869184 = (26948938451 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082F04AtanPositive.hi) = q11EdgeS000G008082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082F04 : EV := ⟨⟨((7106239106913 : Rat) / 1099511627776), ((1776559776783 : Rat) / 274877906944)⟩, ⟨((4249469770439 : Rat) / 2199023255552), ((2124734885251 : Rat) / 1099511627776)⟩, ⟨((862366030431 : Rat) / 549755813888), ((26948938451 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS000G008082F04AtU_exact : edge q11EdgeS000G008082F04U q11EdgeS000G008082Y = q11EdgeS000G008082F04 := by
  refine q11Edge082_exact q11EdgeS000G008082F04U q11EdgeS000G008082Y q11EdgeS000G008082F04LogArgument q11EdgeS000G008082F04AtanArgument q11EdgeS000G008082F04LogValue q11EdgeS000G008082F04AtanValue q11EdgeS000G008082F04
    q11EdgeS000G008082F04LogArgument_exact q11EdgeS000G008082F04AtanArgument_exact q11EdgeS000G008082F04LogValue_exact q11EdgeS000G008082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F04U = N3.frac (34532924420010997202629) (5000212520118395605000) := rfl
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
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (34532924420010997202629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532924420010997202629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082F04LogValue.lo = N3.frac (4249469770439) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082F04LogValue.hi = N3.frac (2124734885251) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249469770439 : Int) * (2199023255552 : Int) = (4249469770439 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) = N3.frac (4249469770439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124734885251 : Int) * (1099511627776 : Int) = (2124734885251 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) = N3.frac (2124734885251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082F04AtanValue.lo = N3.frac (862366030431) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G008082F04AtanValue.hi = N3.frac (26948938451) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249469770439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050446514887 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050446514887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34532924420010997202629 : Int) * (2050446514887 : Int) * (10995583614442624599790148648960000 : Int) = (70807914525867725016344139204037923 : Int) * 5000212520118395605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) - (1 : Rat))) = N3.frac (70807914525867725016344139204037923) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (862366030431 : Int) * (4295149849391650234293026816 : Int) = (100584758133239358296015625 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.lo) = N3.frac (100584758133239358296015625) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70807914525867725016344139204037923 : Int) * 4295149849391650234293026816 + (100584758133239358296015625 : Int) * 10995583614442624599790148648960000) * (10995583614442624599790148648960000 : Int) = (71065411506688817773581939204037923 : Int) * 10995583614442624599790148648960000 * 4295149849391650234293026816 := rfl
  have hBridge57 : ((q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.lo)) = N3.frac (71065411506688817773581939204037923) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124734885251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025223257475 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025223257475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219911672288852491995802972979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34532924420010997202629 : Int) * (1025223257475 : Int) * (219911672288852491995802972979200 : Int) = (1416158290560865985096096640556071 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) - (1 : Rat))) = N3.frac (1416158290560865985096096640556071) (219911672288852491995802972979200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134223432793489069821657088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (26948938451 : Int) * (134223432793489069821657088 : Int) = (3143273691667374888203125 : Int) * 1000042504023679121 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.hi) = N3.frac (3143273691667374888203125) (134223432793489069821657088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219911672288852491995802972979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134223432793489069821657088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219911672288852491995802972979200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1416158290560865985096096640556071 : Int) * 134223432793489069821657088 + (3143273691667374888203125 : Int) * 219911672288852491995802972979200) * (219911672288852491995802972979200 : Int) = (1421308230177293812112928640556071 : Int) * 219911672288852491995802972979200 * 134223432793489069821657088 := rfl
  have hBridge77 : ((q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.hi)) = N3.frac (1421308230177293812112928640556071) (219911672288852491995802972979200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995583614442624599790148648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7106239106913 : Int) * 10995583614442624599790148648960000 ≤ (71065411506688817773581939204037923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6729577835648201945382563503669248 rfl
  have hInt80 : (71065411506688817773581939204037923 : Int) * 1099511627776 < ((7106239106913 : Int)+1) * 10995583614442624599790148648960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4266005778794422654407585145290751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.lo))) = N3.frac (7106239106913) 1099511627776 := root129_rdn_cert (7106239106913 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219911672288852491995802972979200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7106239107132 : Int)-1) * 219911672288852491995802972979200 < (1421308230177293812112928640556071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41796586079232609230907974352895 rfl
  have hInt84 : (1421308230177293812112928640556071 : Int) * 1099511627776 ≤ (7106239107132 : Int) * 219911672288852491995802972979200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178115086209619882764894998626304 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.hi))) = N3.frac (7106239107132) 1099511627776 := root129_rup_cert (7106239107132 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082F04.g.lo = N3.frac (7106239106913) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7106239106913 : Int) * 1099511627776 = (7106239106913 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.lo))) = q11EdgeS000G008082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082F04.g.hi = N3.frac (1776559776783) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7106239107132 : Int) * 274877906944 = (1776559776783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F04AtanValue.hi))) = q11EdgeS000G008082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082F04.l.lo = N3.frac (4249469770439) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249469770439 : Int) * 2199023255552 = (4249469770439 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.lo) = q11EdgeS000G008082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082F04.l.hi = N3.frac (2124734885251) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124734885251 : Int) * 1099511627776 = (2124734885251 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F04LogValue.hi) = q11EdgeS000G008082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082F04.a.lo = N3.frac (862366030431) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862366030431 : Int) * 549755813888 = (862366030431 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G008082F04AtanValue.lo = q11EdgeS000G008082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082F04.a.hi = N3.frac (26948938451) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26948938451 : Int) * 17179869184 = (26948938451 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS000G008082F04AtanValue.hi = q11EdgeS000G008082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082F04_exact : edge (q11EdgeS000G008082X + frequencyEdge 4) q11EdgeS000G008082Y = q11EdgeS000G008082F04 := by
  rw [q11EdgeS000G008082F04U_exact]
  exact q11EdgeS000G008082F04AtU_exact

end Li2Lean.P0.Q11Data
end
