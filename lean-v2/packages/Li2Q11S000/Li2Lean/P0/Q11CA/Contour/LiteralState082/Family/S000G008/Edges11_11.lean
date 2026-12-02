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
def q11EdgeS000G008082F02U : Rat := ((24532499379774205992629 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082F02LogArgument : Rat := ((601849098202386193669279937073804655202331641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082F02AtanArgument : Rat := ((24532499379774205992629 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082F02U_exact : q11EdgeS000G008082X + frequencyEdge 2 = q11EdgeS000G008082F02U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 2 + (5 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (24532499379774205992629 : Int) * 5000212520118395605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G008082X + frequencyEdge 2) = N3.frac (24532499379774205992629) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082F02U = N3.frac (24532499379774205992629) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24532499379774205992629 : Int) * 5000212520118395605000 = (24532499379774205992629 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X + frequencyEdge 2) = q11EdgeS000G008082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082F02LogArgument_exact : q11EdgeS000G008082F02U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082F02LogArgument := by
  have hBridge1 : q11EdgeS000G008082F02U = N3.frac (24532499379774205992629) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24532499379774205992629 : Int) * (24532499379774205992629 : Int) * (25002125246348756772881966719283316025000000 : Int) = (601843525818621801708377437073804655202331641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082F02U * q11EdgeS000G008082F02U) = N3.frac (601843525818621801708377437073804655202331641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02U ^ 2) = (q11EdgeS000G008082F02U * q11EdgeS000G008082F02U) := pow_two q11EdgeS000G008082F02U
  have hBridge8 : (q11EdgeS000G008082F02U ^ 2) = N3.frac (601843525818621801708377437073804655202331641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601843525818621801708377437073804655202331641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (601849098202386193669279937073804655202331641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082F02U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (601849098202386193669279937073804655202331641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082F02LogArgument = N3.frac (601849098202386193669279937073804655202331641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601849098202386193669279937073804655202331641 : Int) * 25002125246348756772881966719283316025000000 = (601849098202386193669279937073804655202331641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082F02U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082F02AtanArgument_exact : q11EdgeS000G008082F02U / q11EdgeS000G008082Y = q11EdgeS000G008082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G008082F02U = N3.frac (24532499379774205992629) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24532499379774205992629 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (24532499379774205992629 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082F02U / q11EdgeS000G008082Y) = N3.frac (24532499379774205992629) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082F02AtanArgument = N3.frac (24532499379774205992629) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24532499379774205992629 : Int) * 74648400950000000000 = (24532499379774205992629 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082F02U / q11EdgeS000G008082Y) = q11EdgeS000G008082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082F02LogK : Int := 5
def q11EdgeS000G008082F02LogDown : Rat := ((103388098749 : Rat) / 137438953472)
def q11EdgeS000G008082F02LogUp : Rat := ((827104789993 : Rat) / 1099511627776)
def q11EdgeS000G008082F02LogY : Rat := ((-34050854723 : Rat) / 240827052221)
theorem q11EdgeS000G008082F02LogK_exact : logRed q11EdgeS000G008082F02LogArgument = q11EdgeS000G008082F02LogK := by
  have hBridge1 : q11EdgeS000G008082F02LogArgument = N3.frac (601849098202386193669279937073804655202331641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7730797757137379976277601272879998594573961 : Int) * 601849098202386193669279937073804655202331641 + (-186095126421208553174698153659454056462411769 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082F02LogArgument.num = (601849098202386193669279937073804655202331641 : Int) ∧ q11EdgeS000G008082F02LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (7730797757137379976277601272879998594573961) (-186095126421208553174698153659454056462411769) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601849098202386193669279937073804655202331641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601849098202386193669279937073804655202331641 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601849098202386193669279937073804655202331641 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (601849098202386193669279937073804655202331641 : Int) * 1 * (400034003941580108366111467508533056400000000 : Int) = (601849098202386193669279937073804655202331641 : Int) * 25002125246348756772881966719283316025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082F02LogArgument / pow2z (4 : Int)) = N3.frac (601849098202386193669279937073804655202331641) (400034003941580108366111467508533056400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400034003941580108366111467508533056400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400034003941580108366111467508533056399999999 rfl
  have hInt41 : (4 : Int) * 400034003941580108366111467508533056400000000 < (601849098202386193669279937073804655202331641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205411278840838147543393941187281740006994922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G008082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601849098202386193669279937073804655202331641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G008082F02LogDown_exact : rdn (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK) = q11EdgeS000G008082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogArgument = N3.frac (601849098202386193669279937073804655202331641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800068007883160216732222935017066112800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601849098202386193669279937073804655202331641 : Int) * 1 * (800068007883160216732222935017066112800000000 : Int) = (601849098202386193669279937073804655202331641 : Int) * 25002125246348756772881966719283316025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK) = N3.frac (601849098202386193669279937073804655202331641) (800068007883160216732222935017066112800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800068007883160216732222935017066112800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827104789992 : Int) * 800068007883160216732222935017066112800000000 ≤ (601849098202386193669279937073804655202331641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504287755104314651221476527538306128899260416 rfl
  have hInt18 : (601849098202386193669279937073804655202331641 : Int) * 1099511627776 < ((827104789992 : Int)+1) * 800068007883160216732222935017066112800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295780252778845565510746407478759983900739583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK)) = N3.frac (827104789992) 1099511627776 := root129_rdn_cert (827104789992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F02LogDown = N3.frac (103388098749) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827104789992 : Int) * 137438953472 = (103388098749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK)) = q11EdgeS000G008082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F02LogUp_exact : rup (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK) = q11EdgeS000G008082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogArgument = N3.frac (601849098202386193669279937073804655202331641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800068007883160216732222935017066112800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601849098202386193669279937073804655202331641 : Int) * 1 * (800068007883160216732222935017066112800000000 : Int) = (601849098202386193669279937073804655202331641 : Int) * 25002125246348756772881966719283316025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK) = N3.frac (601849098202386193669279937073804655202331641) (800068007883160216732222935017066112800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800068007883160216732222935017066112800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827104789993 : Int)-1) * 800068007883160216732222935017066112800000000 < (601849098202386193669279937073804655202331641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504287755104314651221476527538306128899260415 rfl
  have hInt18 : (601849098202386193669279937073804655202331641 : Int) * 1099511627776 ≤ (827104789993 : Int) * 800068007883160216732222935017066112800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295780252778845565510746407478759983900739584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK)) = N3.frac (827104789993) 1099511627776 := root129_rup_cert (827104789993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F02LogUp = N3.frac (827104789993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827104789993 : Int) * 1099511627776 = (827104789993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082F02LogArgument / pow2z q11EdgeS000G008082F02LogK)) = q11EdgeS000G008082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F02LogY_exact : logCoordinate q11EdgeS000G008082F02LogDown = q11EdgeS000G008082F02LogY := by
  have hBridge1 : q11EdgeS000G008082F02LogDown = N3.frac (103388098749) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103388098749 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34050854723 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082F02LogDown - (1 : Rat)) = N3.frac (-34050854723) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103388098749 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240827052221 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082F02LogDown + (1 : Rat)) = N3.frac (240827052221) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34050854723 : Int) * 137438953472 * (240827052221 : Int) = (-34050854723 : Int) * 137438953472 * (240827052221 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082F02LogDown - (1 : Rat)) / (q11EdgeS000G008082F02LogDown + (1 : Rat))) = N3.frac (-34050854723) (240827052221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082F02LogDown = ((q11EdgeS000G008082F02LogDown - (1 : Rat)) / (q11EdgeS000G008082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082F02LogDown = N3.frac (-34050854723) (240827052221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt23 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34050854723 : Int) * 240827052221 = (-34050854723 : Int) * 240827052221 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082F02LogDown = q11EdgeS000G008082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082F02LogH0 : Rat := ((327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844 : Rat) / 324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495)
def q11EdgeS000G008082F02LogH1 : Rat := ((1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781 : Rat) / 5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695)
def q11EdgeS000G008082F02LogH2 : Rat := ((19593911355158349746717530226923209489265904055512314673316511657964704 : Rat) / 96568796271131643122494015015681633094470537525861059617491429055663895)
def q11EdgeS000G008082F02LogH3 : Rat := ((48324552811841250490234706648324142875022801065 : Rat) / 333009232269328646198218592314124782471972596819)
def q11EdgeS000G008082F02LogH4 : Rat := ((648409506262320534021812 : Rat) / 5741769239064169842251259)
def q11EdgeS000G008082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F02LogP1 : Rat := ((1159460707366851406729 : Rat) / 57997669081456261032841)
def q11EdgeS000G008082F02LogP2 : Rat := ((1344349131927639431954481749425046186479441 : Rat) / 3363729618882107537355743356708331136080531281)
def q11EdgeS000G008082F02LogP3 : Rat := ((1558719995452833458797586334055752998555841583280566790887558489 : Rat) / 195088477315417460853523262657942693120142500052244564883821068799321)
def q11EdgeS000G008082F02LogP4 : Rat := ((1807274588514597690319197258506674756641105168566055741010160257085333733153915672481 : Rat) / 11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961)
def q11EdgeS000G008082F02LogP5 : Rat := ((2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649 : Rat) / 656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201)
def q11EdgeS000G008082F02LogP6 : Rat := ((2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121 : Rat) / 38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041)
theorem q11EdgeS000G008082F02LogH6_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 6 0 = q11EdgeS000G008082F02LogH6 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082F02LogH5_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 5 1 = q11EdgeS000G008082F02LogH5 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159460707366851406729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57997669081456261032841 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH6)) = q11EdgeS000G008082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 5 0 q11EdgeS000G008082F02LogH6 q11EdgeS000G008082F02LogH5 q11EdgeS000G008082F02LogH6_exact hBridge32
theorem q11EdgeS000G008082F02LogH4_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 4 2 = q11EdgeS000G008082F02LogH4 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH4 = N3.frac (648409506262320534021812) (5741769239064169842251259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637974359896018871361251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159460707366851406729 : Int) * (1 : Int) * (637974359896018871361251 : Int) = (1159460707366851406729 : Int) * 57997669081456261032841 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH5) = N3.frac (1159460707366851406729) (637974359896018871361251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637974359896018871361251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5741769239064169842251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637974359896018871361251 + (1159460707366851406729 : Int) * 9) * (5741769239064169842251259 : Int) = (648409506262320534021812 : Int) * 9 * 637974359896018871361251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH5)) = N3.frac (648409506262320534021812) (5741769239064169842251259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5741769239064169842251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5741769239064169842251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648409506262320534021812 : Int) * 5741769239064169842251259 = (648409506262320534021812 : Int) * 5741769239064169842251259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH5)) = q11EdgeS000G008082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 4 1 q11EdgeS000G008082F02LogH5 q11EdgeS000G008082F02LogH4 q11EdgeS000G008082F02LogH5_exact hBridge32
theorem q11EdgeS000G008082F02LogH3_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 3 3 = q11EdgeS000G008082F02LogH3 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH3 = N3.frac (48324552811841250490234706648324142875022801065) (333009232269328646198218592314124782471972596819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F02LogH4 = N3.frac (648409506262320534021812) (5741769239064169842251259) := rfl
  have hInt19 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5741769239064169842251259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333009232269328646198218592314124782471972596819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159460707366851406729 : Int) * (648409506262320534021812 : Int) * (333009232269328646198218592314124782471972596819 : Int) = (751805344794301033346336317734888236169572948 : Int) * 57997669081456261032841 * 5741769239064169842251259 := rfl
  have hBridge23 : ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH4) = N3.frac (751805344794301033346336317734888236169572948) (333009232269328646198218592314124782471972596819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333009232269328646198218592314124782471972596819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333009232269328646198218592314124782471972596819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 333009232269328646198218592314124782471972596819 + (751805344794301033346336317734888236169572948 : Int) * 7) * (333009232269328646198218592314124782471972596819 : Int) = (48324552811841250490234706648324142875022801065 : Int) * 7 * 333009232269328646198218592314124782471972596819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH4)) = N3.frac (48324552811841250490234706648324142875022801065) (333009232269328646198218592314124782471972596819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333009232269328646198218592314124782471972596819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333009232269328646198218592314124782471972596819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48324552811841250490234706648324142875022801065 : Int) * 333009232269328646198218592314124782471972596819 = (48324552811841250490234706648324142875022801065 : Int) * 333009232269328646198218592314124782471972596819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH4)) = q11EdgeS000G008082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 3 2 q11EdgeS000G008082F02LogH4 q11EdgeS000G008082F02LogH3 q11EdgeS000G008082F02LogH4_exact hBridge32
theorem q11EdgeS000G008082F02LogH2_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 2 4 = q11EdgeS000G008082F02LogH2 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH2 = N3.frac (19593911355158349746717530226923209489265904055512314673316511657964704) (96568796271131643122494015015681633094470537525861059617491429055663895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F02LogH3 = N3.frac (48324552811841250490234706648324142875022801065) (333009232269328646198218592314124782471972596819) := rfl
  have hInt19 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333009232269328646198218592314124782471972596819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19313759254226328624498803003136326618894107505172211923498285811132779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159460707366851406729 : Int) * (48324552811841250490234706648324142875022801065 : Int) * (19313759254226328624498803003136326618894107505172211923498285811132779 : Int) = (56030420186404224443745444757376574074359310068020549963645169366385 : Int) * 57997669081456261032841 * 333009232269328646198218592314124782471972596819 := rfl
  have hBridge23 : ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH3) = N3.frac (56030420186404224443745444757376574074359310068020549963645169366385) (19313759254226328624498803003136326618894107505172211923498285811132779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19313759254226328624498803003136326618894107505172211923498285811132779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96568796271131643122494015015681633094470537525861059617491429055663895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19313759254226328624498803003136326618894107505172211923498285811132779 + (56030420186404224443745444757376574074359310068020549963645169366385 : Int) * 5) * (96568796271131643122494015015681633094470537525861059617491429055663895 : Int) = (19593911355158349746717530226923209489265904055512314673316511657964704 : Int) * 5 * 19313759254226328624498803003136326618894107505172211923498285811132779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH3)) = N3.frac (19593911355158349746717530226923209489265904055512314673316511657964704) (96568796271131643122494015015681633094470537525861059617491429055663895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96568796271131643122494015015681633094470537525861059617491429055663895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96568796271131643122494015015681633094470537525861059617491429055663895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19593911355158349746717530226923209489265904055512314673316511657964704 : Int) * 96568796271131643122494015015681633094470537525861059617491429055663895 = (19593911355158349746717530226923209489265904055512314673316511657964704 : Int) * 96568796271131643122494015015681633094470537525861059617491429055663895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH3)) = q11EdgeS000G008082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 2 3 q11EdgeS000G008082F02LogH3 q11EdgeS000G008082F02LogH2 q11EdgeS000G008082F02LogH3_exact hBridge32
theorem q11EdgeS000G008082F02LogH1_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 1 5 = q11EdgeS000G008082F02LogH1 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH1 = N3.frac (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781) (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F02LogH2 = N3.frac (19593911355158349746717530226923209489265904055512314673316511657964704) (96568796271131643122494015015681633094470537525861059617491429055663895) := rfl
  have hInt19 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96568796271131643122494015015681633094470537525861059617491429055663895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159460707366851406729 : Int) * (19593911355158349746717530226923209489265904055512314673316511657964704 : Int) * (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) = (22718370319935282238245545861335761723084712017795234146630675386406568262473207759430093216 : Int) * 57997669081456261032841 * 96568796271131643122494015015681633094470537525861059617491429055663895 := rfl
  have hBridge23 : ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH2) = N3.frac (22718370319935282238245545861335761723084712017795234146630675386406568262473207759430093216) (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 + (22718370319935282238245545861335761723084712017795234146630675386406568262473207759430093216 : Int) * 3) * (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) = (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781 : Int) * 3 * 5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH2)) = N3.frac (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781) (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781 : Int) * 5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 = (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781 : Int) * 5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH2)) = q11EdgeS000G008082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 1 4 q11EdgeS000G008082F02LogH2 q11EdgeS000G008082F02LogH1 q11EdgeS000G008082F02LogH2_exact hBridge32
theorem q11EdgeS000G008082F02LogH0_exact : hsum (q11EdgeS000G008082F02LogY ^ 2) 0 6 = q11EdgeS000G008082F02LogH0 := by
  have hBridge1 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt2 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge6 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge8 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F02LogH0 = N3.frac (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844) (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F02LogH1 = N3.frac (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781) (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695) := rfl
  have hInt19 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159460707366851406729 : Int) * (1889640066895822072215937566943167400200970082369928217365588727897447310522450801430647751781 : Int) * (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) = (2190963408631774271949910019521089225343107282949144798473806352626522393460053497912814214189485342641541065134349 : Int) * 57997669081456261032841 * 5600765089727660369933076063245494915433656111056398949656874157533122226779932781013652975695 := rfl
  have hBridge23 : ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH1) = N3.frac (2190963408631774271949910019521089225343107282949144798473806352626522393460053497912814214189485342641541065134349) (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 + (2190963408631774271949910019521089225343107282949144798473806352626522393460053497912814214189485342641541065134349 : Int) * 1) * (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) = (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844 : Int) * 1 * 324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH1)) = N3.frac (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844) (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844 : Int) * 324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 = (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844 : Int) * 324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F02LogY ^ 2) * q11EdgeS000G008082F02LogH1)) = q11EdgeS000G008082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 0 5 q11EdgeS000G008082F02LogH1 q11EdgeS000G008082F02LogH0 q11EdgeS000G008082F02LogH1_exact hBridge32
theorem q11EdgeS000G008082F02LogP0_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F02LogP0 := by
  have hBridge1 : q11EdgeS000G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082F02LogP1_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F02LogP1 := by
  have hBridge1 : q11EdgeS000G008082F02LogP1 = N3.frac (1159460707366851406729) (57997669081456261032841) := rfl
  have hBridge2 : q11EdgeS000G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt4 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge8 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge10 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1159460707366851406729 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 1 * 57997669081456261032841 := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogP0 * (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1159460707366851406729 : Int) * 57997669081456261032841 = (1159460707366851406729 : Int) * 57997669081456261032841 := rfl
  have hBridge19 : (q11EdgeS000G008082F02LogP0 * (q11EdgeS000G008082F02LogY ^ 2)) = q11EdgeS000G008082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 0 q11EdgeS000G008082F02LogP0 q11EdgeS000G008082F02LogP1 q11EdgeS000G008082F02LogP0_exact hBridge19
theorem q11EdgeS000G008082F02LogP2_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F02LogP2 := by
  have hBridge1 : q11EdgeS000G008082F02LogP2 = N3.frac (1344349131927639431954481749425046186479441) (3363729618882107537355743356708331136080531281) := rfl
  have hBridge2 : q11EdgeS000G008082F02LogP1 = N3.frac (1159460707366851406729) (57997669081456261032841) := rfl
  have hBridge3 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt4 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge8 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge10 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge9.trans hBridge8
  have hInt11 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363729618882107537355743356708331136080531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1159460707366851406729 : Int) * (1159460707366851406729 : Int) * (3363729618882107537355743356708331136080531281 : Int) = (1344349131927639431954481749425046186479441 : Int) * 57997669081456261032841 * 57997669081456261032841 := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogP1 * (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (1344349131927639431954481749425046186479441) (3363729618882107537355743356708331136080531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363729618882107537355743356708331136080531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363729618882107537355743356708331136080531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1344349131927639431954481749425046186479441 : Int) * 3363729618882107537355743356708331136080531281 = (1344349131927639431954481749425046186479441 : Int) * 3363729618882107537355743356708331136080531281 := rfl
  have hBridge19 : (q11EdgeS000G008082F02LogP1 * (q11EdgeS000G008082F02LogY ^ 2)) = q11EdgeS000G008082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 1 q11EdgeS000G008082F02LogP1 q11EdgeS000G008082F02LogP2 q11EdgeS000G008082F02LogP1_exact hBridge19
theorem q11EdgeS000G008082F02LogP3_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F02LogP3 := by
  have hBridge1 : q11EdgeS000G008082F02LogP3 = N3.frac (1558719995452833458797586334055752998555841583280566790887558489) (195088477315417460853523262657942693120142500052244564883821068799321) := rfl
  have hBridge2 : q11EdgeS000G008082F02LogP2 = N3.frac (1344349131927639431954481749425046186479441) (3363729618882107537355743356708331136080531281) := rfl
  have hBridge3 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt4 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge8 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge10 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge9.trans hBridge8
  have hInt11 : (3363729618882107537355743356708331136080531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195088477315417460853523262657942693120142500052244564883821068799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1344349131927639431954481749425046186479441 : Int) * (1159460707366851406729 : Int) * (195088477315417460853523262657942693120142500052244564883821068799321 : Int) = (1558719995452833458797586334055752998555841583280566790887558489 : Int) * 3363729618882107537355743356708331136080531281 * 57997669081456261032841 := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogP2 * (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (1558719995452833458797586334055752998555841583280566790887558489) (195088477315417460853523262657942693120142500052244564883821068799321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195088477315417460853523262657942693120142500052244564883821068799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195088477315417460853523262657942693120142500052244564883821068799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1558719995452833458797586334055752998555841583280566790887558489 : Int) * 195088477315417460853523262657942693120142500052244564883821068799321 = (1558719995452833458797586334055752998555841583280566790887558489 : Int) * 195088477315417460853523262657942693120142500052244564883821068799321 := rfl
  have hBridge19 : (q11EdgeS000G008082F02LogP2 * (q11EdgeS000G008082F02LogY ^ 2)) = q11EdgeS000G008082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 2 q11EdgeS000G008082F02LogP2 q11EdgeS000G008082F02LogP3 q11EdgeS000G008082F02LogP2_exact hBridge19
theorem q11EdgeS000G008082F02LogP4_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F02LogP4 := by
  have hBridge1 : q11EdgeS000G008082F02LogP4 = N3.frac (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481) (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961) := rfl
  have hBridge2 : q11EdgeS000G008082F02LogP3 = N3.frac (1558719995452833458797586334055752998555841583280566790887558489) (195088477315417460853523262657942693120142500052244564883821068799321) := rfl
  have hBridge3 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt4 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge8 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge10 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge9.trans hBridge8
  have hInt11 : (195088477315417460853523262657942693120142500052244564883821068799321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1558719995452833458797586334055752998555841583280566790887558489 : Int) * (1159460707366851406729 : Int) * (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 : Int) = (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481 : Int) * 195088477315417460853523262657942693120142500052244564883821068799321 * 57997669081456261032841 := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogP3 * (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481) (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481 : Int) * 11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 = (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481 : Int) * 11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 := rfl
  have hBridge19 : (q11EdgeS000G008082F02LogP3 * (q11EdgeS000G008082F02LogY ^ 2)) = q11EdgeS000G008082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 3 q11EdgeS000G008082F02LogP3 q11EdgeS000G008082F02LogP4 q11EdgeS000G008082F02LogP3_exact hBridge19
theorem q11EdgeS000G008082F02LogP5_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F02LogP5 := by
  have hBridge1 : q11EdgeS000G008082F02LogP5 = N3.frac (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649) (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201) := rfl
  have hBridge2 : q11EdgeS000G008082F02LogP4 = N3.frac (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481) (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961) := rfl
  have hBridge3 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt4 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge8 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge10 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge9.trans hBridge8
  have hInt11 : (11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1807274588514597690319197258506674756641105168566055741010160257085333733153915672481 : Int) * (1159460707366851406729 : Int) * (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 : Int) = (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649 : Int) * 11314676948944768424107224370192919021078093153649290807387624560672974195515015719219500961 * 57997669081456261032841 := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogP4 * (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649) (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649 : Int) * 656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 = (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649 : Int) * 656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 := rfl
  have hBridge19 : (q11EdgeS000G008082F02LogP4 * (q11EdgeS000G008082F02LogY ^ 2)) = q11EdgeS000G008082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 4 q11EdgeS000G008082F02LogP4 q11EdgeS000G008082F02LogP5 q11EdgeS000G008082F02LogP4_exact hBridge19
theorem q11EdgeS000G008082F02LogP6_exact : (q11EdgeS000G008082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F02LogP6 := by
  have hBridge1 : q11EdgeS000G008082F02LogP6 = N3.frac (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121) (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041) := rfl
  have hBridge2 : q11EdgeS000G008082F02LogP5 = N3.frac (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649) (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201) := rfl
  have hBridge3 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hInt4 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge8 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge10 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge9.trans hBridge8
  have hInt11 : (656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095463872805270742980218298265702696871362640316816331746739526212066595367071374835151774391294883524649 : Int) * (1159460707366851406729 : Int) * (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 : Int) = (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121 : Int) * 656224889448479857398536456550114283628391657550825021208805595696645008426626266126286850480014926803854452060201 * 57997669081456261032841 := rfl
  have hBridge15 : (q11EdgeS000G008082F02LogP5 * (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121) (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121 : Int) * 38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 = (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121 : Int) * 38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 := rfl
  have hBridge19 : (q11EdgeS000G008082F02LogP5 * (q11EdgeS000G008082F02LogY ^ 2)) = q11EdgeS000G008082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02LogY ^ 2) 5 q11EdgeS000G008082F02LogP5 q11EdgeS000G008082F02LogP6 q11EdgeS000G008082F02LogP5_exact hBridge19
def q11EdgeS000G008082F02LogPositive : QI := ⟨((3497596972385 : Rat) / 1099511627776), ((874399243107 : Rat) / 274877906944)⟩
theorem q11EdgeS000G008082F02LogPositive_exact : logPos q11EdgeS000G008082F02LogArgument q11EdgeS000G008082F02LogK = q11EdgeS000G008082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082F02LogArgument q11EdgeS000G008082F02LogK q11EdgeS000G008082F02LogDown q11EdgeS000G008082F02LogUp q11EdgeS000G008082F02LogY q11EdgeS000G008082F02LogH0 q11EdgeS000G008082F02LogP6 q11EdgeS000G008082F02LogPositive
    q11EdgeS000G008082F02LogDown_exact q11EdgeS000G008082F02LogUp_exact q11EdgeS000G008082F02LogY_exact q11EdgeS000G008082F02LogH0_exact q11EdgeS000G008082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02LogDown = N3.frac (103388098749) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G008082F02LogUp = N3.frac (827104789993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082F02LogY = N3.frac (-34050854723) (240827052221) := rfl
  have hBridge7 : q11EdgeS000G008082F02LogH0 = N3.frac (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844) (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495) := rfl
  have hBridge8 : q11EdgeS000G008082F02LogP6 = N3.frac (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121) (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103388098749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103388098748 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240827052221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240827052220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34050854723 : Int) * 1 < (0 : Int) * 240827052221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34050854722 rfl
  have hBridge16 : q11EdgeS000G008082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082F02LogY) = N3.frac (34050854723) (240827052221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34050854723) (240827052221))
  have hInt18 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34050854723 : Int) * (327022283685629303684225456011827659621396977770607530296832576222465801564640055230424805201796874110549494834933844 : Int) * (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) = (-11135388272963056422583209669437170607481281672378217433587267120005007137913304614437891331501960058893840690325371187359945212 : Int) * 240827052221 * 324831320276997529412275545992306570396053870487658385498358769869839279171180001732511990987607388767907953769799495 := rfl
  have hBridge22 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0) = N3.frac (-11135388272963056422583209669437170607481281672378217433587267120005007137913304614437891331501960058893840690325371187359945212) (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11135388272963056422583209669437170607481281672378217433587267120005007137913304614437891331501960058893840690325371187359945212 : Int) * (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) = (-22270776545926112845166419338874341214962563344756434867174534240010014275826609228875782663003920117787681380650742374719890424 : Int) * 1 * 78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) = N3.frac (-22270776545926112845166419338874341214962563344756434867174534240010014275826609228875782663003920117787681380650742374719890424) (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9165760561067928608762792921393657377106138566378354646742448786269944811927158946510032837104640366494251154305401136655105803429997454678064622061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34050854723 : Int) * (2429608024224481158470671094669488607304556350356071019751540877542700703545431100070466852771258739210639147179720691395963121 : Int) * (9165760561067928608762792921393657377106138566378354646742448786269944811927158946510032837104640366494251154305401136655105803429997454678064622061 : Int) = (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * 240827052221 * 38059513981248153213730121403301903753638182793618701313308920943103490232074458168518284157969510699250636053008739935662104428570061041 := rfl
  have hBridge32 : ((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) = N3.frac (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483) (9165760561067928608762792921393657377106138566378354646742448786269944811927158946510032837104640366494251154305401136655105803429997454678064622061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240827052221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34050854723 : Int) * (-34050854723 : Int) * (57997669081456261032841 : Int) = (1159460707366851406729 : Int) * 240827052221 * 240827052221 := rfl
  have hBridge37 : (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) = N3.frac (1159460707366851406729) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082F02LogY ^ 2) = (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogY) := pow_two q11EdgeS000G008082F02LogY
  have hBridge39 : (q11EdgeS000G008082F02LogY ^ 2) = N3.frac (1159460707366851406729) (57997669081456261032841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57997669081456261032841 - (1159460707366851406729 : Int) * 1) * (57997669081456261032841 : Int) = (56838208374089409626112 : Int) * 1 * 57997669081456261032841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2)) = N3.frac (56838208374089409626112) (57997669081456261032841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9165760561067928608762792921393657377106138566378354646742448786269944811927158946510032837104640366494251154305401136655105803429997454678064622061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57997669081456261032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8982523210463972786442613790228613315912690088431457743746629869360014957621270120092903710311060345329002275093056200176591140507348310464137265152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56838208374089409626112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * 57997669081456261032841 * (8982523210463972786442613790228613315912690088431457743746629869360014957621270120092903710311060345329002275093056200176591140507348310464137265152 : Int) = (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * 9165760561067928608762792921393657377106138566378354646742448786269944811927158946510032837104640366494251154305401136655105803429997454678064622061 * (56838208374089409626112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))) = N3.frac (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483) (8982523210463972786442613790228613315912690088431457743746629869360014957621270120092903710311060345329002275093056200176591140507348310464137265152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8982523210463972786442613790228613315912690088431457743746629869360014957621270120092903710311060345329002275093056200176591140507348310464137265152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * (4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 : Int) = (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * 1 * 8982523210463972786442613790228613315912690088431457743746629869360014957621270120092903710311060345329002275093056200176591140507348310464137265152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2)))) = N3.frac (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483) (4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G008082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G008082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827104789993 : Int) * 137438953472 - (103388098749 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G008082F02LogUp - q11EdgeS000G008082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827104789992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103388098749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (827104789992 : Int) = (1 : Int) * 1099511627776 * (103388098749 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082F02LogUp - q11EdgeS000G008082F02LogDown) / q11EdgeS000G008082F02LogDown) = N3.frac (1) (827104789992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22270776545926112845166419338874341214962563344756434867174534240010014275826609228875782663003920117787681380650742374719890424 : Int) * 4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 - (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * 78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395) * (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) = (-210971839675339088678939656262855196892570356329795249053246537622625159150205162404815174016294071873915593343697863254765240036472466119726292154943 : Int) * 78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 * 4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) = N3.frac (-210971839675339088678939656262855196892570356329795249053246537622625159150205162404815174016294071873915593343697863254765240036472466119726292154943) (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210971839675339088678939656262855196892570356329795249053246537622625159150205162404815174016294071873915593343697863254765240036472466119726292154943 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040) * (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 : Int) = (44962693183025387481444180211903905272561408658112896682151332922023435023669009666858950368765229259753491976867508002838400219828708247593637420978632333006237693 : Int) * 741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogK : Rat) * L2.lo)) = N3.frac (44962693183025387481444180211903905272561408658112896682151332922023435023669009666858950368765229259753491976867508002838400219828708247593637420978632333006237693) (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22270776545926112845166419338874341214962563344756434867174534240010014275826609228875782663003920117787681380650742374719890424 : Int) * 4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 + (82730229866702872667135562300906136268031044901941663614630181976602434885495365418905541866501161278705617296593284434441056301836670483 : Int) * 78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395) * (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) = (-210971839648038112822927708282700461333271331361345004235605788629797199097926358892601703428055243057970210121725009546889456173106917540120190895553 : Int) * 78228169331364860200858066353130501693011878120260476740421796581237105457834763875426535727081205978654417631440756795064428395 * 4491261605231986393221306895114306657956345044215728871873314934680007478810635060046451855155530172664501137546528100088295570253674155232068632576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) = N3.frac (-210971839648038112822927708282700461333271331361345004235605788629797199097926358892601703428055243057970210121725009546889456173106917540120190895553) (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827104789992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210971839648038112822927708282700461333271331361345004235605788629797199097926358892601703428055243057970210121725009546889456173106917540120190895553 : Int) * 827104789992 + (1 : Int) * 741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040) * (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) = (-210971839647142146345849942251750334970272682049367514506896304089526584971094417625500094313877005220641171825152848486054885954983473555668300842433 : Int) * 741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 * 827104789992 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogUp - q11EdgeS000G008082F02LogDown) / q11EdgeS000G008082F02LogDown)) = N3.frac (-210971839647142146345849942251750334970272682049367514506896304089526584971094417625500094313877005220641171825152848486054885954983473555668300842433) (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210971839647142146345849942251750334970272682049367514506896304089526584971094417625500094313877005220641171825152848486054885954983473555668300842433 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040) * (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 : Int) = (44962693183563201475599968725763105763450104422061280729452896531996895230624084541745006999327741477805645455471792807395410250955968040810930877208209992194822147 : Int) * 741058164863277754881515637693860598562796932295595263859096964222201234003754784907664556100662478489642687695177136514568769091856235613291324375040 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogUp - q11EdgeS000G008082F02LogDown) / q11EdgeS000G008082F02LogDown)) + ((q11EdgeS000G008082F02LogK : Rat) * L2.hi)) = N3.frac (44962693183563201475599968725763105763450104422061280729452896531996895230624084541745006999327741477805645455471792807395410250955968040810930877208209992194822147) (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497596972385 : Int) * 14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 ≤ (44962693183025387481444180211903905272561408658112896682151332922023435023669009666858950368765229259753491976867508002838400219828708247593637420978632333006237693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9500634580595293365819725035004297086422737274264202264431896018068905116556255616419667926957920253784864591791792093350231608418157845770799377912897391996960768 rfl
  have hInt115 : (44962693183025387481444180211903905272561408658112896682151332922023435023669009666858950368765229259753491976867508002838400219828708247593637420978632333006237693 : Int) * 1099511627776 < ((3497596972385 : Int)+1) * 14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4633928195269837151787308459827943944514399038136525271943091855431942394806865128431722074351712590942512111378548187460482523735472136477341422087102608003039231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogK : Rat) * L2.lo))) = N3.frac (3497596972385) 1099511627776 := root129_rdn_cert (3497596972385 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497596972428 : Int)-1) * 14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 < (44962693183563201475599968725763105763450104422061280729452896531996895230624084541745006999327741477805645455471792807395410250955968040810930877208209992194822147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7181738149202991432457785663018310043586612846766830888608425639369521829232852728166967266364864097613017085417622215594081504749190723404825389357153766785155071 rfl
  have hInt119 : (44962693183563201475599968725763105763450104422061280729452896531996895230624084541745006999327741477805645455471792807395410250955968040810930877208209992194822147 : Int) * 1099511627776 ≤ (3497596972428 : Int) * 14134562775865130517607033494832241030937136312400727536374987873500847511363120744851390001309632844727376703170340280810714132153629982248140800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6952824626662139085149247831813930987350523465633896647766562234131325682130268016684422734944768747114359617752718065216632627404439258843315410642846233214844928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogUp - q11EdgeS000G008082F02LogDown) / q11EdgeS000G008082F02LogDown)) + ((q11EdgeS000G008082F02LogK : Rat) * L2.hi))) = N3.frac (3497596972428) 1099511627776 := root129_rup_cert (3497596972428 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082F02LogPositive.lo = N3.frac (3497596972385) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G008082F02LogPositive.hi = N3.frac (874399243107) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497596972385 : Int) * 1099511627776 = (3497596972385 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogK : Rat) * L2.lo))) = q11EdgeS000G008082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497596972428 : Int) * 274877906944 = (874399243107 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082F02LogY * q11EdgeS000G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082F02LogY) * q11EdgeS000G008082F02LogP6) / ((1 : Rat) - (q11EdgeS000G008082F02LogY ^ 2))))) + ((q11EdgeS000G008082F02LogUp - q11EdgeS000G008082F02LogDown) / q11EdgeS000G008082F02LogDown)) + ((q11EdgeS000G008082F02LogK : Rat) * L2.hi))) = q11EdgeS000G008082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082F02LogValue : QI := ⟨((3497596972385 : Rat) / 1099511627776), ((874399243107 : Rat) / 274877906944)⟩
theorem q11EdgeS000G008082F02LogValue_exact : logI q11EdgeS000G008082F02LogArgument = q11EdgeS000G008082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082F02LogArgument q11EdgeS000G008082F02LogK q11EdgeS000G008082F02LogPositive q11EdgeS000G008082F02LogValue q11EdgeS000G008082F02LogK_exact q11EdgeS000G008082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02LogArgument = N3.frac (601849098202386193669279937073804655202331641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (601849098202386193669279937073804655202331641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601849098202386193669279937073804655202331640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F02LogPositive.lo = N3.frac (3497596972385) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082F02LogPositive.hi = N3.frac (874399243107) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G008082F02LogValue.lo = N3.frac (3497596972385) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082F02LogValue.hi = N3.frac (874399243107) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497596972385 : Int) * 1099511627776 = (3497596972385 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082F02LogPositive.lo = q11EdgeS000G008082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874399243107 : Int) * 274877906944 = (874399243107 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G008082F02LogPositive.hi = q11EdgeS000G008082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082F02AtanMagnitude : Rat := ((24532499379774205992629 : Rat) / 74648400950000000000)
def q11EdgeS000G008082F02AtanReduced : Rat := ((74648400950000000000 : Rat) / 24532499379774205992629)
def q11EdgeS000G008082F02AtanRatio : Rat := ((74648400950000000000 : Rat) / 24532499379774205992629)
def q11EdgeS000G008082F02AtanDown : Rat := ((104551089 : Rat) / 34359738368)
def q11EdgeS000G008082F02AtanUp : Rat := ((3345634849 : Rat) / 1099511627776)
def q11EdgeS000G008082F02AtanIndex : Nat := 0
theorem q11EdgeS000G008082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082F02AtanArgument = q11EdgeS000G008082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082F02AtanArgument = N3.frac (24532499379774205992629) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (24532499379774205992629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532499379774205992629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082F02AtanMagnitude = N3.frac (24532499379774205992629) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532499379774205992629 : Int) * 74648400950000000000 = (24532499379774205992629 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082F02AtanArgument = q11EdgeS000G008082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082F02AtanMagnitude = q11EdgeS000G008082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G008082F02AtanMagnitude = N3.frac (24532499379774205992629) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (24532499379774205992629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24457850978824205992628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (24532499379774205992629 : Int) = (74648400950000000000 : Int) * 1 * (24532499379774205992629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082F02AtanMagnitude) = N3.frac (74648400950000000000) (24532499379774205992629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082F02AtanReduced = N3.frac (74648400950000000000) (24532499379774205992629) := rfl
  have hInt14 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 24532499379774205992629 = (74648400950000000000 : Int) * 24532499379774205992629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082F02AtanMagnitude) = q11EdgeS000G008082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082F02AtanIndex_exact : atIdx q11EdgeS000G008082F02AtanReduced = q11EdgeS000G008082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G008082F02AtanReduced = N3.frac (74648400950000000000) (24532499379774205992629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24532499379774205992629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24532499379774205992628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 24532499379774205992629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23935312172174205992628 rfl
  have hBridge13 : q11EdgeS000G008082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082F02AtanIndex]
theorem q11EdgeS000G008082F02AtanRatio_exact : (q11EdgeS000G008082F02AtanReduced - (q11EdgeS000G008082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082F02AtanReduced * ((q11EdgeS000G008082F02AtanIndex : Rat) / 4)) = q11EdgeS000G008082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G008082F02AtanReduced = N3.frac (74648400950000000000) (24532499379774205992629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 24532499379774205992629) * (24532499379774205992629 : Int) = (74648400950000000000 : Int) * 24532499379774205992629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082F02AtanReduced - ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (24532499379774205992629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24532499379774205992629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082F02AtanReduced * ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082F02AtanReduced * ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (24532499379774205992629 : Int) = (74648400950000000000 : Int) * 24532499379774205992629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F02AtanReduced - ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F02AtanReduced * ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (24532499379774205992629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082F02AtanRatio = N3.frac (74648400950000000000) (24532499379774205992629) := rfl
  have hInt35 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24532499379774205992629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 24532499379774205992629 = (74648400950000000000 : Int) * 24532499379774205992629 := rfl
  have hBridge38 : ((q11EdgeS000G008082F02AtanReduced - ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F02AtanReduced * ((q11EdgeS000G008082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082F02AtanDown_exact : rdn q11EdgeS000G008082F02AtanRatio = q11EdgeS000G008082F02AtanDown := by
  have hBridge1 : q11EdgeS000G008082F02AtanRatio = N3.frac (74648400950000000000) (24532499379774205992629) := rfl
  have hInt2 : 0 < (24532499379774205992629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3345634848 : Int) * 24532499379774205992629 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5899034846729986464608 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((3345634848 : Int)+1) * 24532499379774205992629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18633464533044219528020 rfl
  have hBridge5 : (rdn q11EdgeS000G008082F02AtanRatio) = N3.frac (3345634848) 1099511627776 := root129_rdn_cert (3345634848 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3345634848 : Int) * 34359738368 = (104551089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082F02AtanRatio) = q11EdgeS000G008082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082F02AtanUp_exact : rup q11EdgeS000G008082F02AtanRatio = q11EdgeS000G008082F02AtanUp := by
  have hBridge1 : q11EdgeS000G008082F02AtanRatio = N3.frac (74648400950000000000) (24532499379774205992629) := rfl
  have hInt2 : 0 < (24532499379774205992629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3345634849 : Int)-1) * 24532499379774205992629 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5899034846729986464607 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (3345634849 : Int) * 24532499379774205992629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18633464533044219528021 rfl
  have hBridge5 : (rup q11EdgeS000G008082F02AtanRatio) = N3.frac (3345634849) 1099511627776 := root129_rup_cert (3345634849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F02AtanUp = N3.frac (3345634849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3345634849 : Int) * 1099511627776 = (3345634849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082F02AtanRatio) = q11EdgeS000G008082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082F02AtanH0 : Rat := ((882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933 : Rat) / (385 * 2 ^ 350))
def q11EdgeS000G008082F02AtanH1 : Rat := ((747923368561528841302398110477982042278919338369441649797328720435044262560341935681001 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS000G008082F02AtanH2 : Rat := ((126703012967647310200544755178584236398359108309412490378648749693 : Rat) / (385 * 2 ^ 210))
def q11EdgeS000G008082F02AtanH3 : Rat := ((15331651915684503743112237321774363285955911 : Rat) / (77 * 2 ^ 140))
def q11EdgeS000G008082F02AtanH4 : Rat := ((12986409449519624564375 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G008082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F02AtanP1 : Rat := ((10930930211085921 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G008082F02AtanP2 : Rat := ((119485235279630897430326044418241 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G008082F02AtanP3 : Rat := ((1306084768096826700550654392849589510441310684961 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G008082F02AtanP4 : Rat := ((14276721449828752063640245885557453134719652489003926112133534081 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G008082F02AtanP5 : Rat := ((156057845811191496892564494591968446613256684338262608498239927687681646472773601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G008082F02AtanP6 : Rat := ((1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G008082F02AtanH6_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 6 0 = q11EdgeS000G008082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082F02AtanH5_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 5 1 = q11EdgeS000G008082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10930930211085921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH6)) = q11EdgeS000G008082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F02AtanDown ^ 2) 5 0 q11EdgeS000G008082F02AtanH6 q11EdgeS000G008082F02AtanH5 q11EdgeS000G008082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e72915eb2c252838 : q11EdgeS000G008082F02AtanH4 = N3.frac (12986409449519624564375) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanH4_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 4 2 = q11EdgeS000G008082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH4 = N3.frac (12986409449519624564375) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e72915eb2c252838
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10930930211085921 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-10930930211085921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH5) = N3.frac (-10930930211085921) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-10930930211085921 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12986409449519624564375 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH5)) = N3.frac (12986409449519624564375) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12986409449519624564375 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12986409449519624564375 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH5)) = q11EdgeS000G008082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F02AtanDown ^ 2) 4 1 q11EdgeS000G008082F02AtanH5 q11EdgeS000G008082F02AtanH4 q11EdgeS000G008082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bdd256fd276cd28f : q11EdgeS000G008082F02AtanH3 = N3.frac (15331651915684503743112237321774363285955911) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanH3_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 3 3 = q11EdgeS000G008082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH3 = N3.frac (15331651915684503743112237321774363285955911) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_bdd256fd276cd28f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F02AtanH4 = N3.frac (12986409449519624564375) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e72915eb2c252838
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10930930211085921 : Int) * (12986409449519624564375 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-15772615042809527652712953055035629375 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH4) = N3.frac (-15772615042809527652712953055035629375) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-15772615042809527652712953055035629375 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15331651915684503743112237321774363285955911 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH4)) = N3.frac (15331651915684503743112237321774363285955911) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15331651915684503743112237321774363285955911 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15331651915684503743112237321774363285955911 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH4)) = q11EdgeS000G008082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F02AtanDown ^ 2) 3 2 q11EdgeS000G008082F02AtanH4 q11EdgeS000G008082F02AtanH3 q11EdgeS000G008082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b67a11efe159032d : q11EdgeS000G008082F02AtanH2 = N3.frac (126703012967647310200544755178584236398359108309412490378648749693) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanH2_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 2 4 = q11EdgeS000G008082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH2 = N3.frac (126703012967647310200544755178584236398359108309412490378648749693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_b67a11efe159032d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F02AtanH3 = N3.frac (15331651915684503743112237321774363285955911) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_bdd256fd276cd28f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10930930211085921 : Int) * (15331651915684503743112237321774363285955911 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-167589217111009077574375666350497062310668874631819838829031 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH3) = N3.frac (-167589217111009077574375666350497062310668874631819838829031) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-167589217111009077574375666350497062310668874631819838829031 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126703012967647310200544755178584236398359108309412490378648749693 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH3)) = N3.frac (126703012967647310200544755178584236398359108309412490378648749693) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126703012967647310200544755178584236398359108309412490378648749693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126703012967647310200544755178584236398359108309412490378648749693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH3)) = q11EdgeS000G008082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F02AtanDown ^ 2) 2 3 q11EdgeS000G008082F02AtanH3 q11EdgeS000G008082F02AtanH2 q11EdgeS000G008082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cef78d0294dbef46 : q11EdgeS000G008082F02AtanH1 = N3.frac (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanH1_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 1 5 = q11EdgeS000G008082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH1 = N3.frac (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_cef78d0294dbef46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F02AtanH2 = N3.frac (126703012967647310200544755178584236398359108309412490378648749693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_b67a11efe159032d
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10930930211085921 : Int) * (126703012967647310200544755178584236398359108309412490378648749693 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-1384981792283667198241216357578926135764888544021961539685771477962414554445372253 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH2) = N3.frac (-1384981792283667198241216357578926135764888544021961539685771477962414554445372253) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-1384981792283667198241216357578926135764888544021961539685771477962414554445372253 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH2)) = N3.frac (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH2)) = q11EdgeS000G008082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F02AtanDown ^ 2) 1 4 q11EdgeS000G008082F02AtanH2 q11EdgeS000G008082F02AtanH1 q11EdgeS000G008082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b27941ab217ace0 : q11EdgeS000G008082F02AtanH0 = N3.frac (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanH0_exact : hsum (-q11EdgeS000G008082F02AtanDown ^ 2) 0 6 = q11EdgeS000G008082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge8 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (-10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F02AtanH0 = N3.frac (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3b27941ab217ace0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F02AtanH1 = N3.frac (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_cef78d0294dbef46
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10930930211085921 : Int) * (747923368561528841302398110477982042278919338369441649797328720435044262560341935681001 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-2725166048328788515830127737382210968104165793089769412481114444431211557910519104436373276358952762307 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH1) = N3.frac (-2725166048328788515830127737382210968104165793089769412481114444431211557910519104436373276358952762307) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-2725166048328788515830127737382210968104165793089769412481114444431211557910519104436373276358952762307 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH1)) = N3.frac (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F02AtanDown ^ 2)) * q11EdgeS000G008082F02AtanH1)) = q11EdgeS000G008082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F02AtanDown ^ 2) 0 5 q11EdgeS000G008082F02AtanH1 q11EdgeS000G008082F02AtanH0 q11EdgeS000G008082F02AtanH1_exact hBridge33
theorem q11EdgeS000G008082F02AtanP0_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_130d3da7ef03fd8d : q11EdgeS000G008082F02AtanP1 = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanP1_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP1 = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_130d3da7ef03fd8d
  have hBridge2 : q11EdgeS000G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge10 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10930930211085921 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02AtanP0 * (q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10930930211085921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (10930930211085921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F02AtanP0 * (q11EdgeS000G008082F02AtanDown ^ 2)) = q11EdgeS000G008082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02AtanDown ^ 2) 0 q11EdgeS000G008082F02AtanP0 q11EdgeS000G008082F02AtanP1 q11EdgeS000G008082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d81c446cbd275e0 : q11EdgeS000G008082F02AtanP2 = N3.frac (119485235279630897430326044418241) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanP2_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP2 = N3.frac (119485235279630897430326044418241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6d81c446cbd275e0
  have hBridge2 : q11EdgeS000G008082F02AtanP1 = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_130d3da7ef03fd8d
  have hBridge3 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge10 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10930930211085921 : Int) * (10930930211085921 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (119485235279630897430326044418241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02AtanP1 * (q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (119485235279630897430326044418241) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119485235279630897430326044418241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (119485235279630897430326044418241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F02AtanP1 * (q11EdgeS000G008082F02AtanDown ^ 2)) = q11EdgeS000G008082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02AtanDown ^ 2) 1 q11EdgeS000G008082F02AtanP1 q11EdgeS000G008082F02AtanP2 q11EdgeS000G008082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3081bf7ecab4780c : q11EdgeS000G008082F02AtanP3 = N3.frac (1306084768096826700550654392849589510441310684961) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanP3_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP3 = N3.frac (1306084768096826700550654392849589510441310684961) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3081bf7ecab4780c
  have hBridge2 : q11EdgeS000G008082F02AtanP2 = N3.frac (119485235279630897430326044418241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6d81c446cbd275e0
  have hBridge3 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge10 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119485235279630897430326044418241 : Int) * (10930930211085921 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (1306084768096826700550654392849589510441310684961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02AtanP2 * (q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (1306084768096826700550654392849589510441310684961) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1306084768096826700550654392849589510441310684961 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (1306084768096826700550654392849589510441310684961 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F02AtanP2 * (q11EdgeS000G008082F02AtanDown ^ 2)) = q11EdgeS000G008082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02AtanDown ^ 2) 2 q11EdgeS000G008082F02AtanP2 q11EdgeS000G008082F02AtanP3 q11EdgeS000G008082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b36d1f50e1c41be5 : q11EdgeS000G008082F02AtanP4 = N3.frac (14276721449828752063640245885557453134719652489003926112133534081) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanP4_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP4 = N3.frac (14276721449828752063640245885557453134719652489003926112133534081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b36d1f50e1c41be5
  have hBridge2 : q11EdgeS000G008082F02AtanP3 = N3.frac (1306084768096826700550654392849589510441310684961) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3081bf7ecab4780c
  have hBridge3 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge10 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1306084768096826700550654392849589510441310684961 : Int) * (10930930211085921 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (14276721449828752063640245885557453134719652489003926112133534081 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02AtanP3 * (q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (14276721449828752063640245885557453134719652489003926112133534081) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14276721449828752063640245885557453134719652489003926112133534081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (14276721449828752063640245885557453134719652489003926112133534081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F02AtanP3 * (q11EdgeS000G008082F02AtanDown ^ 2)) = q11EdgeS000G008082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02AtanDown ^ 2) 3 q11EdgeS000G008082F02AtanP3 q11EdgeS000G008082F02AtanP4 q11EdgeS000G008082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81ece1bd3c4bb26b : q11EdgeS000G008082F02AtanP5 = N3.frac (156057845811191496892564494591968446613256684338262608498239927687681646472773601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanP5_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP5 = N3.frac (156057845811191496892564494591968446613256684338262608498239927687681646472773601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_81ece1bd3c4bb26b
  have hBridge2 : q11EdgeS000G008082F02AtanP4 = N3.frac (14276721449828752063640245885557453134719652489003926112133534081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b36d1f50e1c41be5
  have hBridge3 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge10 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14276721449828752063640245885557453134719652489003926112133534081 : Int) * (10930930211085921 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (156057845811191496892564494591968446613256684338262608498239927687681646472773601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02AtanP4 * (q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (156057845811191496892564494591968446613256684338262608498239927687681646472773601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156057845811191496892564494591968446613256684338262608498239927687681646472773601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (156057845811191496892564494591968446613256684338262608498239927687681646472773601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F02AtanP4 * (q11EdgeS000G008082F02AtanDown ^ 2)) = q11EdgeS000G008082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02AtanDown ^ 2) 4 q11EdgeS000G008082F02AtanP4 q11EdgeS000G008082F02AtanP5 q11EdgeS000G008082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4dc81b0345df2e6c : q11EdgeS000G008082F02AtanP6 = N3.frac (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanP6_exact : (q11EdgeS000G008082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G008082F02AtanP6 = N3.frac (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_4dc81b0345df2e6c
  have hBridge2 : q11EdgeS000G008082F02AtanP5 = N3.frac (156057845811191496892564494591968446613256684338262608498239927687681646472773601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_81ece1bd3c4bb26b
  have hBridge3 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104551089 : Int) * (104551089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10930930211085921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F02AtanDown ^ 2) = (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanDown) := pow_two q11EdgeS000G008082F02AtanDown
  have hBridge10 : (q11EdgeS000G008082F02AtanDown ^ 2) = N3.frac (10930930211085921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156057845811191496892564494591968446613256684338262608498239927687681646472773601 : Int) * (10930930211085921 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F02AtanP5 * (q11EdgeS000G008082F02AtanDown ^ 2)) = N3.frac (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F02AtanP5 * (q11EdgeS000G008082F02AtanDown ^ 2)) = q11EdgeS000G008082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F02AtanDown ^ 2) 5 q11EdgeS000G008082F02AtanP5 q11EdgeS000G008082F02AtanP6 q11EdgeS000G008082F02AtanP5_exact hBridge19
def q11EdgeS000G008082F02AtanSeries : QI := ⟨((1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Rat) / (5005 * 2 ^ 455)), ((1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS000G008082F02AtanShifted : QI := ⟨((1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Rat) / (5005 * 2 ^ 455)), ((1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS000G008082F02AtanPositive : QI := ⟨((13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539 : Rat) / (95462799072265625 * 2 ^ 455)), ((13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS000G008082F02AtanValue : QI := ⟨((1723763201655 : Rat) / 1099511627776), ((1723763201657 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_614f061f4f6ae278 : q11EdgeS000G008082F02AtanSeries.lo = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18d06b7185046c0f : q11EdgeS000G008082F02AtanSeries.hi = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanSeries_exact : atser q11EdgeS000G008082F02AtanRatio = q11EdgeS000G008082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082F02AtanRatio q11EdgeS000G008082F02AtanDown q11EdgeS000G008082F02AtanUp q11EdgeS000G008082F02AtanH0 q11EdgeS000G008082F02AtanP6 q11EdgeS000G008082F02AtanSeries
    q11EdgeS000G008082F02AtanDown_exact q11EdgeS000G008082F02AtanUp_exact q11EdgeS000G008082F02AtanH0_exact q11EdgeS000G008082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02AtanDown = N3.frac (104551089) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G008082F02AtanUp = N3.frac (3345634849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082F02AtanH0 = N3.frac (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3b27941ab217ace0
  have hBridge7 : q11EdgeS000G008082F02AtanP6 = N3.frac (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_4dc81b0345df2e6c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (104551089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104551089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (104551089 : Int) * (882994241990129203181650214563566089995709416663995142869559222049520876082508740587852706574122030370767933 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (92318009580797535443343794749704494432523424839775439277723001615270219522660342680478500643921917494154861161429037 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanH0) = N3.frac (92318009580797535443343794749704494432523424839775439277723001615270219522660342680478500643921917494154861161429037) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104551089 : Int) * (1705857421454541581459189239805800044983424644832262918060104027472511954806315838880746991571521 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) = N3.frac (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) / (13 : Rat)) = N3.frac (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((92318009580797535443343794749704494432523424839775439277723001615270219522660342680478500643921917494154861161429037 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanH0) - ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) / (13 : Rat))) = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((92318009580797535443343794749704494432523424839775439277723001615270219522660342680478500643921917494154861161429037 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (178349251091804286337340444078778543219266033566651310417501643525537042440519105032930639102276341936369 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1416868291181190468971141331856712694757791664769921876493557850058202233378371421934617837091357516614985964484162675298008875204110097009 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanH0) + ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) / (13 : Rat))) = N3.frac (1416868291181190468971141331856712694757791664769921876493557850058202233378371421934617837091357516614985964484162675298008875204110097009) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3345634849 : Int) * 34359738368 - (104551089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G008082F02AtanUp - q11EdgeS000G008082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1416868291181190468971141331856712694757791664769921876493557850058202233378371421934617837091357516614985964484162675298008875204110097009 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanH0) + ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F02AtanUp - q11EdgeS000G008082F02AtanDown)) = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082F02AtanSeries.lo = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_614f061f4f6ae278
  have hBridge52 : q11EdgeS000G008082F02AtanSeries.hi = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_18d06b7185046c0f
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanH0) - ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) / (13 : Rat))) = q11EdgeS000G008082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanH0) + ((q11EdgeS000G008082F02AtanDown * q11EdgeS000G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F02AtanUp - q11EdgeS000G008082F02AtanDown)) = q11EdgeS000G008082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_be6a9678aa35419d : q11EdgeS000G008082F02AtanShifted.lo = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9378813a6daa2034 : q11EdgeS000G008082F02AtanShifted.hi = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanShifted_exact : atanS q11EdgeS000G008082F02AtanReduced = q11EdgeS000G008082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082F02AtanReduced q11EdgeS000G008082F02AtanRatio q11EdgeS000G008082F02AtanIndex q11EdgeS000G008082F02AtanSeries q11EdgeS000G008082F02AtanShifted
    q11EdgeS000G008082F02AtanIndex_exact q11EdgeS000G008082F02AtanRatio_exact q11EdgeS000G008082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02AtanSeries.lo = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_614f061f4f6ae278
  have hBridge5 : q11EdgeS000G008082F02AtanSeries.hi = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_18d06b7185046c0f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082F02AtanSeries.lo) = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082F02AtanSeries.hi) = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082F02AtanShifted.lo = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_be6a9678aa35419d
  have hBridge17 : q11EdgeS000G008082F02AtanShifted.hi = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9378813a6daa2034
  have hInt18 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082F02AtanSeries.lo) = q11EdgeS000G008082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082F02AtanSeries.hi) = q11EdgeS000G008082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28758031583620a6 : q11EdgeS000G008082F02AtanPositive.lo = N3.frac (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efd916a6f08b7bf7 : q11EdgeS000G008082F02AtanPositive.hi = N3.frac (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F02AtanPositive_exact : atanP q11EdgeS000G008082F02AtanMagnitude = q11EdgeS000G008082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082F02AtanMagnitude q11EdgeS000G008082F02AtanReduced q11EdgeS000G008082F02AtanShifted q11EdgeS000G008082F02AtanPositive
    q11EdgeS000G008082F02AtanReduced_exact q11EdgeS000G008082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02AtanMagnitude = N3.frac (24532499379774205992629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (24532499379774205992629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24457850978824205992628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082F02AtanShifted.lo = N3.frac (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_be6a9678aa35419d
  have hBridge24 : q11EdgeS000G008082F02AtanShifted.hi = N3.frac (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9378813a6daa2034
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (1416868291604689364816926194289267717695906103725591052587794970380719637582966748032248337680806732391085164568923509369719839468148660849 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539 : Int) * 100000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F02AtanShifted.hi) = N3.frac (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (1416868291181190468971141331856575365834450975469442124351617190579923398532525100425596360825842853092306764773287318705900122420819092879 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973 : Int) * 200000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F02AtanShifted.lo) = N3.frac (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082F02AtanPositive.lo = N3.frac (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_28758031583620a6
  have hBridge46 : q11EdgeS000G008082F02AtanPositive.hi = N3.frac (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_efd916a6f08b7bf7
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F02AtanShifted.hi) = q11EdgeS000G008082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F02AtanShifted.lo) = q11EdgeS000G008082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082F02AtanValue_exact : atanI q11EdgeS000G008082F02AtanArgument = q11EdgeS000G008082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082F02AtanArgument q11EdgeS000G008082F02AtanMagnitude q11EdgeS000G008082F02AtanPositive q11EdgeS000G008082F02AtanValue
    q11EdgeS000G008082F02AtanMagnitude_exact q11EdgeS000G008082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02AtanArgument = N3.frac (24532499379774205992629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (24532499379774205992629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532499379774205992629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F02AtanPositive.lo = N3.frac (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_28758031583620a6
  have hBridge10 : q11EdgeS000G008082F02AtanPositive.hi = N3.frac (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_efd916a6f08b7bf7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723763201655 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3082689719955071300737329046427374584430212965373794436993115135701148515608542951812844878414225902175390911565282653599288337818599854626028367867019264 rfl
  have hInt13 : (13923870327007951501915804179866138319730863733834797591173375412306468084066185063476469881145998536752171909877582941611582280813571534562760010753323539 : Int) * 1099511627776 < ((1723763201655 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5798725844252722857464247268219751134417382274470021216592965056923606457554437043908801139218553994386172615386285267683281684523236945373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS000G008082F02AtanPositive.lo) = N3.frac (1723763201655) 1099511627776 := root129_rdn_cert (1723763201655 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723763201657 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3082689768781169720526275036642586489142751847862713641174343692654013385701996874222507606967525835723436781265491299339881757975093449234896705235714047 rfl
  have hInt17 : (13923870327016029102360101868619197332023135331690995044723289997159724566185632982437462231620161594218626102486262973271052919589521420677389718775188973 : Int) * 1099511627776 ≤ (1723763201657 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5798725795426624437675301278004539229704843391981102012411736499970741587460983121499138410665254060838126745686076621942688264366743350765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS000G008082F02AtanPositive.hi) = N3.frac (1723763201657) 1099511627776 := root129_rup_cert (1723763201657 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082F02AtanValue.lo = N3.frac (1723763201655) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082F02AtanValue.hi = N3.frac (1723763201657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723763201655 : Int) * 1099511627776 = (1723763201655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082F02AtanPositive.lo) = q11EdgeS000G008082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723763201657 : Int) * 1099511627776 = (1723763201657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082F02AtanPositive.hi) = q11EdgeS000G008082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082F02 : EV := ⟨⟨((3211324629385 : Rat) / 1099511627776), ((802831157373 : Rat) / 274877906944)⟩, ⟨((3497596972385 : Rat) / 2199023255552), ((874399243107 : Rat) / 549755813888)⟩, ⟨((1723763201655 : Rat) / 1099511627776), ((1723763201657 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082F02AtU_exact : edge q11EdgeS000G008082F02U q11EdgeS000G008082Y = q11EdgeS000G008082F02 := by
  refine q11Edge082_exact q11EdgeS000G008082F02U q11EdgeS000G008082Y q11EdgeS000G008082F02LogArgument q11EdgeS000G008082F02AtanArgument q11EdgeS000G008082F02LogValue q11EdgeS000G008082F02AtanValue q11EdgeS000G008082F02
    q11EdgeS000G008082F02LogArgument_exact q11EdgeS000G008082F02AtanArgument_exact q11EdgeS000G008082F02LogValue_exact q11EdgeS000G008082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F02U = N3.frac (24532499379774205992629) (5000212520118395605000) := rfl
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
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (24532499379774205992629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532499379774205992629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082F02LogValue.lo = N3.frac (3497596972385) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082F02LogValue.hi = N3.frac (874399243107) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497596972385 : Int) * (2199023255552 : Int) = (3497596972385 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) = N3.frac (3497596972385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874399243107 : Int) * (549755813888 : Int) = (874399243107 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) = N3.frac (874399243107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082F02AtanValue.lo = N3.frac (1723763201655) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082F02AtanValue.hi = N3.frac (1723763201657) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497596972385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298573716833 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298573716833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24532499379774205992629 : Int) * (1298573716833 : Int) * (10995583614442624599790148648960000 : Int) = (31857258902796657900149622731223957 : Int) * 5000212520118395605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) - (1 : Rat))) = N3.frac (31857258902796657900149622731223957) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1723763201655 : Int) * (8590299698783300468586053632 : Int) = (201056510343747099331640625 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.lo) = N3.frac (201056510343747099331640625) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31857258902796657900149622731223957 : Int) * 8590299698783300468586053632 + (201056510343747099331640625 : Int) * 10995583614442624599790148648960000) * (10995583614442624599790148648960000 : Int) = (32114611236036654187294122731223957 : Int) * 10995583614442624599790148648960000 * 8590299698783300468586053632 := rfl
  have hBridge57 : ((q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.lo)) = N3.frac (32114611236036654187294122731223957) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874399243107 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324643429219 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) - (1 : Rat)) = N3.frac (324643429219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (161699759035920949996913950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24532499379774205992629 : Int) * (324643429219 : Int) * (161699759035920949996913950720000 : Int) = (468489101527228755492351670425103 : Int) * 5000212520118395605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) - (1 : Rat))) = N3.frac (468489101527228755492351670425103) (161699759035920949996913950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1723763201657 : Int) * (8590299698783300468586053632 : Int) = (201056510343980375584609375 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.hi) = N3.frac (201056510343980375584609375) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (161699759035920949996913950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((468489101527228755492351670425103 : Int) * 8590299698783300468586053632 + (201056510343980375584609375 : Int) * 161699759035920949996913950720000) * (2748895903610656149947537162240000 : Int) = (8028652809272962563557053397226751 : Int) * 161699759035920949996913950720000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.hi)) = N3.frac (8028652809272962563557053397226751) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995583614442624599790148648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3211324629385 : Int) * 10995583614442624599790148648960000 ≤ (32114611236036654187294122731223957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6340820004784202190445436188229632 rfl
  have hInt80 : (32114611236036654187294122731223957 : Int) * 1099511627776 < ((3211324629385 : Int)+1) * 10995583614442624599790148648960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4654763609658422409344712460730367 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.lo))) = N3.frac (3211324629385) 1099511627776 := root129_rdn_cert (3211324629385 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748895903610656149947537162240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3211324629492 : Int)-1) * 2748895903610656149947537162240000 < (8028652809272962563557053397226751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252325512850320812614160561995775 rfl
  have hInt84 : (8028652809272962563557053397226751 : Int) * 1099511627776 ≤ (3211324629492 : Int) * 2748895903610656149947537162240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2496570390760335337333376600244224 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.hi))) = N3.frac (3211324629492) 1099511627776 := root129_rup_cert (3211324629492 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082F02.g.lo = N3.frac (3211324629385) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3211324629385 : Int) * 1099511627776 = (3211324629385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.lo))) = q11EdgeS000G008082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082F02.g.hi = N3.frac (802831157373) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3211324629492 : Int) * 274877906944 = (802831157373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F02AtanValue.hi))) = q11EdgeS000G008082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082F02.l.lo = N3.frac (3497596972385) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497596972385 : Int) * 2199023255552 = (3497596972385 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.lo) = q11EdgeS000G008082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082F02.l.hi = N3.frac (874399243107) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874399243107 : Int) * 549755813888 = (874399243107 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F02LogValue.hi) = q11EdgeS000G008082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082F02.a.lo = N3.frac (1723763201655) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1723763201655 : Int) * 1099511627776 = (1723763201655 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082F02AtanValue.lo = q11EdgeS000G008082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082F02.a.hi = N3.frac (1723763201657) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1723763201657 : Int) * 1099511627776 = (1723763201657 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082F02AtanValue.hi = q11EdgeS000G008082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082F02_exact : edge (q11EdgeS000G008082X + frequencyEdge 2) q11EdgeS000G008082Y = q11EdgeS000G008082F02 := by
  rw [q11EdgeS000G008082F02U_exact]
  exact q11EdgeS000G008082F02AtU_exact

end Li2Lean.P0.Q11Data
end
