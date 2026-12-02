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
def q11EdgeS001G029082P05U : Rat := ((9553008467190441557 : Rat) / 6267793145541902500)
def q11EdgeS001G029082P05LogArgument : Rat := ((91843152240064087828578094224632584249 : Rat) / 39285230915302056574810383319506250000)
def q11EdgeS001G029082P05AtanArgument : Rat := ((9553008467190441557 : Rat) / 763663188750000000)
theorem q11EdgeS001G029082P05U_exact : q11EdgeS001G029082X - pinnedEdge 5 = q11EdgeS001G029082P05U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (28 : Int) * 12535586291083805000) * (6267793145541902500 : Int) = (9553008467190441557 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 5) = N3.frac (9553008467190441557) (6267793145541902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P05U = N3.frac (9553008467190441557) (6267793145541902500) := rfl
  have hInt9 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9553008467190441557 : Int) * 6267793145541902500 = (9553008467190441557 : Int) * 6267793145541902500 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 5) = q11EdgeS001G029082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P05LogArgument_exact : q11EdgeS001G029082P05U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P05LogArgument := by
  have hBridge1 : q11EdgeS001G029082P05U = N3.frac (9553008467190441557) (6267793145541902500) := rfl
  have hInt2 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9553008467190441557 : Int) * (9553008467190441557 : Int) * (39285230915302056574810383319506250000 : Int) = (91259970774212269702015594224632584249 : Int) * 6267793145541902500 * 6267793145541902500 := rfl
  have hBridge6 : (q11EdgeS001G029082P05U * q11EdgeS001G029082P05U) = N3.frac (91259970774212269702015594224632584249) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05U ^ 2) = (q11EdgeS001G029082P05U * q11EdgeS001G029082P05U) := pow_two q11EdgeS001G029082P05U
  have hBridge8 : (q11EdgeS001G029082P05U ^ 2) = N3.frac (91259970774212269702015594224632584249) (39285230915302056574810383319506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((91259970774212269702015594224632584249 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 39285230915302056574810383319506250000) * (39285230915302056574810383319506250000 : Int) = (91843152240064087828578094224632584249 : Int) * 39285230915302056574810383319506250000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P05U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (91843152240064087828578094224632584249) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P05LogArgument = N3.frac (91843152240064087828578094224632584249) (39285230915302056574810383319506250000) := rfl
  have hInt23 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91843152240064087828578094224632584249 : Int) * 39285230915302056574810383319506250000 = (91843152240064087828578094224632584249 : Int) * 39285230915302056574810383319506250000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P05U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P05AtanArgument_exact : q11EdgeS001G029082P05U / q11EdgeS001G029082Y = q11EdgeS001G029082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P05U = N3.frac (9553008467190441557) (6267793145541902500) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (763663188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9553008467190441557 : Int) * 2507117258216761 * (763663188750000000 : Int) = (9553008467190441557 : Int) * 6267793145541902500 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P05U / q11EdgeS001G029082Y) = N3.frac (9553008467190441557) (763663188750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P05AtanArgument = N3.frac (9553008467190441557) (763663188750000000) := rfl
  have hInt10 : (763663188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (763663188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9553008467190441557 : Int) * 763663188750000000 = (9553008467190441557 : Int) * 763663188750000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P05U / q11EdgeS001G029082Y) = q11EdgeS001G029082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P05LogK : Int := 1
def q11EdgeS001G029082P05LogDown : Rat := ((1285249080465 : Rat) / 1099511627776)
def q11EdgeS001G029082P05LogUp : Rat := ((642624540233 : Rat) / 549755813888)
def q11EdgeS001G029082P05LogY : Rat := ((185737452689 : Rat) / 2384760708241)
theorem q11EdgeS001G029082P05LogK_exact : logRed q11EdgeS001G029082P05LogArgument = q11EdgeS001G029082P05LogK := by
  have hBridge1 : q11EdgeS001G029082P05LogArgument = N3.frac (91843152240064087828578094224632584249) (39285230915302056574810383319506250000) := rfl
  have hInt2 : (39285230915302056574810383319506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16218971627360805836921570115822478249 : Int) * 91843152240064087828578094224632584249 + (-37917595127810774627172183162957342954 : Int) * 39285230915302056574810383319506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P05LogArgument.num = (91843152240064087828578094224632584249 : Int) ∧ q11EdgeS001G029082P05LogArgument.den = (39285230915302056574810383319506250000 : Nat) := N3.canonical hInt2 (16218971627360805836921570115822478249) (-37917595127810774627172183162957342954) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 91843152240064087828578094224632584249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91843152240064087828578094224632584249 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91843152240064087828578094224632584249 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39285230915302056574810383319506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39285230915302056574810383319506250000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39285230915302056574810383319506250000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91843152240064087828578094224632584249 : Int) * 1 * (157140923661208226299241533278025000000 : Int) = (91843152240064087828578094224632584249 : Int) * 39285230915302056574810383319506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P05LogArgument / pow2z (2 : Int)) = N3.frac (91843152240064087828578094224632584249) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91843152240064087828578094224632584249 : Int) * 3 ≤ (4 : Int) * 157140923661208226299241533278025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353034237924640641711231850438202247253 rfl
  have hBridge42 : (q11EdgeS001G029082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (91843152240064087828578094224632584249 : Int) * 3 < (2 : Int) * 157140923661208226299241533278025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38752390602224189112748783882152247252 rfl
  have hBridge46 : (q11EdgeS001G029082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91843152240064087828578094224632584249 : Int) - (Nat.log2 39285230915302056574810383319506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G029082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS001G029082P05LogDown_exact : rdn (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK) = q11EdgeS001G029082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogArgument = N3.frac (91843152240064087828578094224632584249) (39285230915302056574810383319506250000) := rfl
  have hInt10 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78570461830604113149620766639012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91843152240064087828578094224632584249 : Int) * 1 * (78570461830604113149620766639012500000 : Int) = (91843152240064087828578094224632584249 : Int) * 39285230915302056574810383319506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK) = N3.frac (91843152240064087828578094224632584249) (78570461830604113149620766639012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78570461830604113149620766639012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285249080465 : Int) * 78570461830604113149620766639012500000 ≤ (91843152240064087828578094224632584249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57528909963624346202513082506636000224 rfl
  have hInt18 : (91843152240064087828578094224632584249 : Int) * 1099511627776 < ((1285249080465 : Int)+1) * 78570461830604113149620766639012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21041551866979766947107684132376499775 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK)) = N3.frac (1285249080465) 1099511627776 := root129_rdn_cert (1285249080465 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P05LogDown = N3.frac (1285249080465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285249080465 : Int) * 1099511627776 = (1285249080465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK)) = q11EdgeS001G029082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P05LogUp_exact : rup (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK) = q11EdgeS001G029082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogArgument = N3.frac (91843152240064087828578094224632584249) (39285230915302056574810383319506250000) := rfl
  have hInt10 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78570461830604113149620766639012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91843152240064087828578094224632584249 : Int) * 1 * (78570461830604113149620766639012500000 : Int) = (91843152240064087828578094224632584249 : Int) * 39285230915302056574810383319506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK) = N3.frac (91843152240064087828578094224632584249) (78570461830604113149620766639012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78570461830604113149620766639012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285249080466 : Int)-1) * 78570461830604113149620766639012500000 < (91843152240064087828578094224632584249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57528909963624346202513082506636000223 rfl
  have hInt18 : (91843152240064087828578094224632584249 : Int) * 1099511627776 ≤ (1285249080466 : Int) * 78570461830604113149620766639012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21041551866979766947107684132376499776 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK)) = N3.frac (1285249080466) 1099511627776 := root129_rup_cert (1285249080466 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P05LogUp = N3.frac (642624540233) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285249080466 : Int) * 549755813888 = (642624540233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P05LogArgument / pow2z q11EdgeS001G029082P05LogK)) = q11EdgeS001G029082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P05LogY_exact : logCoordinate q11EdgeS001G029082P05LogDown = q11EdgeS001G029082P05LogY := by
  have hBridge1 : q11EdgeS001G029082P05LogDown = N3.frac (1285249080465) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1285249080465 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (185737452689 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P05LogDown - (1 : Rat)) = N3.frac (185737452689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1285249080465 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2384760708241 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P05LogDown + (1 : Rat)) = N3.frac (2384760708241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185737452689 : Int) * 1099511627776 * (2384760708241 : Int) = (185737452689 : Int) * 1099511627776 * (2384760708241 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P05LogDown - (1 : Rat)) / (q11EdgeS001G029082P05LogDown + (1 : Rat))) = N3.frac (185737452689) (2384760708241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P05LogDown = ((q11EdgeS001G029082P05LogDown - (1 : Rat)) / (q11EdgeS001G029082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P05LogDown = N3.frac (185737452689) (2384760708241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt23 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185737452689 : Int) * 2384760708241 = (185737452689 : Int) * 2384760708241 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P05LogDown = q11EdgeS001G029082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P05LogH0 : Rat := ((20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548 : Rat) / 20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465)
def q11EdgeS001G029082P05LogH1 : Rat := ((1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523 : Rat) / 3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265)
def q11EdgeS001G029082P05LogH2 : Rat := ((128023196002342040633015670325805202656480529919760471791868132941704111623008 : Rat) / 637341332995481776900920521260780609640633504876772373391413976063116537273065)
def q11EdgeS001G029082P05LogH3 : Rat := ((3217131123931934668661267224658647836139709941556399 : Rat) / 22413643752632799136334784206797541343851498334070773)
def q11EdgeS001G029082P05LogH4 : Rat := ((62868405603253861798431380 : Rat) / 563021279921441476606094019)
def q11EdgeS001G029082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P05LogP1 : Rat := ((34498401331398513330721 : Rat) / 5687083635570115925314081)
def q11EdgeS001G029082P05LogP2 : Rat := ((1190139694422238717199091992054064345122379841 : Rat) / 32342920277969407123138216748625600784778496874561)
def q11EdgeS001G029082P05LogP3 : Rat := ((41057916818606379971068367267593747365559896113121937611795016395361 : Rat) / 183936892639388680202285864721726005668292497799934306895068968560783993441)
def q11EdgeS001G029082P05LogP4 : Rat := ((1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281 : Rat) / 1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721)
def q11EdgeS001G029082P05LogP5 : Rat := ((48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601 : Rat) / 5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401)
def q11EdgeS001G029082P05LogP6 : Rat := ((1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321 : Rat) / 33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481)
theorem q11EdgeS001G029082P05LogH6_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 6 0 = q11EdgeS001G029082P05LogH6 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P05LogH5_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 5 1 = q11EdgeS001G029082P05LogH5 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34498401331398513330721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5687083635570115925314081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH6)) = q11EdgeS001G029082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 5 0 q11EdgeS001G029082P05LogH6 q11EdgeS001G029082P05LogH5 q11EdgeS001G029082P05LogH6_exact hBridge32
theorem q11EdgeS001G029082P05LogH4_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 4 2 = q11EdgeS001G029082P05LogH4 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH4 = N3.frac (62868405603253861798431380) (563021279921441476606094019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62557919991271275178454891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34498401331398513330721 : Int) * (1 : Int) * (62557919991271275178454891 : Int) = (34498401331398513330721 : Int) * 5687083635570115925314081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH5) = N3.frac (34498401331398513330721) (62557919991271275178454891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62557919991271275178454891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563021279921441476606094019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62557919991271275178454891 + (34498401331398513330721 : Int) * 9) * (563021279921441476606094019 : Int) = (62868405603253861798431380 : Int) * 9 * 62557919991271275178454891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH5)) = N3.frac (62868405603253861798431380) (563021279921441476606094019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563021279921441476606094019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563021279921441476606094019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62868405603253861798431380 : Int) * 563021279921441476606094019 = (62868405603253861798431380 : Int) * 563021279921441476606094019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH5)) = q11EdgeS001G029082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 4 1 q11EdgeS001G029082P05LogH5 q11EdgeS001G029082P05LogH4 q11EdgeS001G029082P05LogH5_exact hBridge32
theorem q11EdgeS001G029082P05LogH3_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 3 3 = q11EdgeS001G029082P05LogH3 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH3 = N3.frac (3217131123931934668661267224658647836139709941556399) (22413643752632799136334784206797541343851498334070773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P05LogH4 = N3.frac (62868405603253861798431380) (563021279921441476606094019) := rfl
  have hInt19 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563021279921441476606094019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3201949107518971305190683458113934477693071190581539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34498401331398513330721 : Int) * (62868405603253861798431380 : Int) * (3201949107518971305190683458113934477693071190581539 : Int) = (2168859487566194781511966649244765492376964424980 : Int) * 5687083635570115925314081 * 563021279921441476606094019 := rfl
  have hBridge23 : ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH4) = N3.frac (2168859487566194781511966649244765492376964424980) (3201949107518971305190683458113934477693071190581539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3201949107518971305190683458113934477693071190581539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22413643752632799136334784206797541343851498334070773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3201949107518971305190683458113934477693071190581539 + (2168859487566194781511966649244765492376964424980 : Int) * 7) * (22413643752632799136334784206797541343851498334070773 : Int) = (3217131123931934668661267224658647836139709941556399 : Int) * 7 * 3201949107518971305190683458113934477693071190581539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH4)) = N3.frac (3217131123931934668661267224658647836139709941556399) (22413643752632799136334784206797541343851498334070773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22413643752632799136334784206797541343851498334070773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22413643752632799136334784206797541343851498334070773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3217131123931934668661267224658647836139709941556399 : Int) * 22413643752632799136334784206797541343851498334070773 = (3217131123931934668661267224658647836139709941556399 : Int) * 22413643752632799136334784206797541343851498334070773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH4)) = q11EdgeS001G029082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 3 2 q11EdgeS001G029082P05LogH4 q11EdgeS001G029082P05LogH3 q11EdgeS001G029082P05LogH4_exact hBridge32
theorem q11EdgeS001G029082P05LogH2_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 2 4 = q11EdgeS001G029082P05LogH2 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH2 = N3.frac (128023196002342040633015670325805202656480529919760471791868132941704111623008) (637341332995481776900920521260780609640633504876772373391413976063116537273065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P05LogH3 = N3.frac (3217131123931934668661267224658647836139709941556399) (22413643752632799136334784206797541343851498334070773) := rfl
  have hInt19 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22413643752632799136334784206797541343851498334070773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127468266599096355380184104252156121928126700975354474678282795212623307454613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34498401331398513330721 : Int) * (3217131123931934668661267224658647836139709941556399 : Int) * (127468266599096355380184104252156121928126700975354474678282795212623307454613 : Int) = (110985880649137050566313214729816145670765788881199422717067545816160833679 : Int) * 5687083635570115925314081 * 22413643752632799136334784206797541343851498334070773 := rfl
  have hBridge23 : ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH3) = N3.frac (110985880649137050566313214729816145670765788881199422717067545816160833679) (127468266599096355380184104252156121928126700975354474678282795212623307454613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127468266599096355380184104252156121928126700975354474678282795212623307454613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (637341332995481776900920521260780609640633504876772373391413976063116537273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127468266599096355380184104252156121928126700975354474678282795212623307454613 + (110985880649137050566313214729816145670765788881199422717067545816160833679 : Int) * 5) * (637341332995481776900920521260780609640633504876772373391413976063116537273065 : Int) = (128023196002342040633015670325805202656480529919760471791868132941704111623008 : Int) * 5 * 127468266599096355380184104252156121928126700975354474678282795212623307454613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH3)) = N3.frac (128023196002342040633015670325805202656480529919760471791868132941704111623008) (637341332995481776900920521260780609640633504876772373391413976063116537273065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (637341332995481776900920521260780609640633504876772373391413976063116537273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (637341332995481776900920521260780609640633504876772373391413976063116537273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128023196002342040633015670325805202656480529919760471791868132941704111623008 : Int) * 637341332995481776900920521260780609640633504876772373391413976063116537273065 = (128023196002342040633015670325805202656480529919760471791868132941704111623008 : Int) * 637341332995481776900920521260780609640633504876772373391413976063116537273065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH3)) = q11EdgeS001G029082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 2 3 q11EdgeS001G029082P05LogH3 q11EdgeS001G029082P05LogH2 q11EdgeS001G029082P05LogH3_exact hBridge32
theorem q11EdgeS001G029082P05LogH1_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 1 5 = q11EdgeS001G029082P05LogH1 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH1 = N3.frac (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523) (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P05LogH2 = N3.frac (128023196002342040633015670325805202656480529919760471791868132941704111623008) (637341332995481776900920521260780609640633504876772373391413976063116537273065) := rfl
  have hInt19 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (637341332995481776900920521260780609640633504876772373391413976063116537273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34498401331398513330721 : Int) * (128023196002342040633015670325805202656480529919760471791868132941704111623008 : Int) * (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) = (4416595595417089483939724622440962400991175763706314436439582392940865806564769882672193287176828768 : Int) * 5687083635570115925314081 * 637341332995481776900920521260780609640633504876772373391413976063116537273065 := rfl
  have hBridge23 : ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH2) = N3.frac (4416595595417089483939724622440962400991175763706314436439582392940865806564769882672193287176828768) (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 + (4416595595417089483939724622440962400991175763706314436439582392940865806564769882672193287176828768 : Int) * 3) * (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) = (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523 : Int) * 3 * 3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH2)) = N3.frac (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523) (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523 : Int) * 3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 = (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523 : Int) * 3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH2)) = q11EdgeS001G029082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 1 4 q11EdgeS001G029082P05LogH2 q11EdgeS001G029082P05LogH1 q11EdgeS001G029082P05LogH2_exact hBridge32
theorem q11EdgeS001G029082P05LogH0_exact : hsum (q11EdgeS001G029082P05LogY ^ 2) 0 6 = q11EdgeS001G029082P05LogH0 := by
  have hBridge1 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt2 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge6 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge8 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P05LogH0 = N3.frac (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548) (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P05LogH1 = N3.frac (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523) (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265) := rfl
  have hInt19 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34498401331398513330721 : Int) * (1212621083979099884869131401344081235972144561877981574173030508157782431157170011161800571688305671523 : Int) * (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) = (41833488818026487911430210044013292485981397061922629085775652626850408880017234821695246406076951188270980624516785290758083 : Int) * 5687083635570115925314081 * 3624613465151048386155575030164920820713460158342825779209772777294524696051815723837385135203386528265 := rfl
  have hBridge23 : ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH1) = N3.frac (41833488818026487911430210044013292485981397061922629085775652626850408880017234821695246406076951188270980624516785290758083) (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 + (41833488818026487911430210044013292485981397061922629085775652626850408880017234821695246406076951188270980624516785290758083 : Int) * 1) * (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) = (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548 : Int) * 1 * 20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH1)) = N3.frac (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548) (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548 : Int) * 20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 = (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548 : Int) * 20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P05LogY ^ 2) * q11EdgeS001G029082P05LogH1)) = q11EdgeS001G029082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 0 5 q11EdgeS001G029082P05LogH1 q11EdgeS001G029082P05LogH0 q11EdgeS001G029082P05LogH1_exact hBridge32
theorem q11EdgeS001G029082P05LogP0_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P05LogP0 := by
  have hBridge1 : q11EdgeS001G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P05LogP1_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P05LogP1 := by
  have hBridge1 : q11EdgeS001G029082P05LogP1 = N3.frac (34498401331398513330721) (5687083635570115925314081) := rfl
  have hBridge2 : q11EdgeS001G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt4 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge8 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge10 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34498401331398513330721 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 1 * 5687083635570115925314081 := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogP0 * (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34498401331398513330721 : Int) * 5687083635570115925314081 = (34498401331398513330721 : Int) * 5687083635570115925314081 := rfl
  have hBridge19 : (q11EdgeS001G029082P05LogP0 * (q11EdgeS001G029082P05LogY ^ 2)) = q11EdgeS001G029082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 0 q11EdgeS001G029082P05LogP0 q11EdgeS001G029082P05LogP1 q11EdgeS001G029082P05LogP0_exact hBridge19
theorem q11EdgeS001G029082P05LogP2_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P05LogP2 := by
  have hBridge1 : q11EdgeS001G029082P05LogP2 = N3.frac (1190139694422238717199091992054064345122379841) (32342920277969407123138216748625600784778496874561) := rfl
  have hBridge2 : q11EdgeS001G029082P05LogP1 = N3.frac (34498401331398513330721) (5687083635570115925314081) := rfl
  have hBridge3 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt4 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge8 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge10 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge9.trans hBridge8
  have hInt11 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32342920277969407123138216748625600784778496874561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34498401331398513330721 : Int) * (34498401331398513330721 : Int) * (32342920277969407123138216748625600784778496874561 : Int) = (1190139694422238717199091992054064345122379841 : Int) * 5687083635570115925314081 * 5687083635570115925314081 := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogP1 * (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (1190139694422238717199091992054064345122379841) (32342920277969407123138216748625600784778496874561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32342920277969407123138216748625600784778496874561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32342920277969407123138216748625600784778496874561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1190139694422238717199091992054064345122379841 : Int) * 32342920277969407123138216748625600784778496874561 = (1190139694422238717199091992054064345122379841 : Int) * 32342920277969407123138216748625600784778496874561 := rfl
  have hBridge19 : (q11EdgeS001G029082P05LogP1 * (q11EdgeS001G029082P05LogY ^ 2)) = q11EdgeS001G029082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 1 q11EdgeS001G029082P05LogP1 q11EdgeS001G029082P05LogP2 q11EdgeS001G029082P05LogP1_exact hBridge19
theorem q11EdgeS001G029082P05LogP3_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P05LogP3 := by
  have hBridge1 : q11EdgeS001G029082P05LogP3 = N3.frac (41057916818606379971068367267593747365559896113121937611795016395361) (183936892639388680202285864721726005668292497799934306895068968560783993441) := rfl
  have hBridge2 : q11EdgeS001G029082P05LogP2 = N3.frac (1190139694422238717199091992054064345122379841) (32342920277969407123138216748625600784778496874561) := rfl
  have hBridge3 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt4 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge8 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge10 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge9.trans hBridge8
  have hInt11 : (32342920277969407123138216748625600784778496874561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183936892639388680202285864721726005668292497799934306895068968560783993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1190139694422238717199091992054064345122379841 : Int) * (34498401331398513330721 : Int) * (183936892639388680202285864721726005668292497799934306895068968560783993441 : Int) = (41057916818606379971068367267593747365559896113121937611795016395361 : Int) * 32342920277969407123138216748625600784778496874561 * 5687083635570115925314081 := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogP2 * (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (41057916818606379971068367267593747365559896113121937611795016395361) (183936892639388680202285864721726005668292497799934306895068968560783993441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183936892639388680202285864721726005668292497799934306895068968560783993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183936892639388680202285864721726005668292497799934306895068968560783993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41057916818606379971068367267593747365559896113121937611795016395361 : Int) * 183936892639388680202285864721726005668292497799934306895068968560783993441 = (41057916818606379971068367267593747365559896113121937611795016395361 : Int) * 183936892639388680202285864721726005668292497799934306895068968560783993441 := rfl
  have hBridge19 : (q11EdgeS001G029082P05LogP2 * (q11EdgeS001G029082P05LogY ^ 2)) = q11EdgeS001G029082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 2 q11EdgeS001G029082P05LogP2 q11EdgeS001G029082P05LogP3 q11EdgeS001G029082P05LogP2_exact hBridge19
theorem q11EdgeS001G029082P05LogP4_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P05LogP4 := by
  have hBridge1 : q11EdgeS001G029082P05LogP4 = N3.frac (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281) (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721) := rfl
  have hBridge2 : q11EdgeS001G029082P05LogP3 = N3.frac (41057916818606379971068367267593747365559896113121937611795016395361) (183936892639388680202285864721726005668292497799934306895068968560783993441) := rfl
  have hBridge3 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt4 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge8 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge10 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge9.trans hBridge8
  have hInt11 : (183936892639388680202285864721726005668292497799934306895068968560783993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41057916818606379971068367267593747365559896113121937611795016395361 : Int) * (34498401331398513330721 : Int) * (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 : Int) = (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281 : Int) * 183936892639388680202285864721726005668292497799934306895068968560783993441 * 5687083635570115925314081 := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogP3 * (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281) (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281 : Int) * 1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 = (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281 : Int) * 1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 := rfl
  have hBridge19 : (q11EdgeS001G029082P05LogP3 * (q11EdgeS001G029082P05LogY ^ 2)) = q11EdgeS001G029082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 3 q11EdgeS001G029082P05LogP3 q11EdgeS001G029082P05LogP4 q11EdgeS001G029082P05LogP3_exact hBridge19
theorem q11EdgeS001G029082P05LogP5_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P05LogP5 := by
  have hBridge1 : q11EdgeS001G029082P05LogP5 = N3.frac (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601) (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401) := rfl
  have hBridge2 : q11EdgeS001G029082P05LogP4 = N3.frac (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281) (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721) := rfl
  have hBridge3 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt4 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge8 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge10 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge9.trans hBridge8
  have hInt11 : (1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1416432492239459751542845295304083925939921341778910672437111120064178340904715115483185281 : Int) * (34498401331398513330721 : Int) * (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 : Int) = (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601 : Int) * 1046064492107084671329170282875879024736929338627078146958087381614581441861995879895349245368942721 * 5687083635570115925314081 := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogP4 * (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601) (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601 : Int) * 5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 = (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601 : Int) * 5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 := rfl
  have hBridge19 : (q11EdgeS001G029082P05LogP4 * (q11EdgeS001G029082P05LogY ^ 2)) = q11EdgeS001G029082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 4 q11EdgeS001G029082P05LogP4 q11EdgeS001G029082P05LogP5 q11EdgeS001G029082P05LogP4_exact hBridge19
theorem q11EdgeS001G029082P05LogP6_exact : (q11EdgeS001G029082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P05LogP6 := by
  have hBridge1 : q11EdgeS001G029082P05LogP6 = N3.frac (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321) (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481) := rfl
  have hBridge2 : q11EdgeS001G029082P05LogP5 = N3.frac (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601) (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401) := rfl
  have hBridge3 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hInt4 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge8 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge10 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge9.trans hBridge8
  have hInt11 : (5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48864656576109892693570417528938459357550343149100913794187604381484997844152558326075023623334847334601672317601 : Int) * (34498401331398513330721 : Int) * (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 : Int) = (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321 : Int) * 5949056254813165927731312772065368493781181583849360808950878170285913250662828832110141063201497152026448766989654823754401 * 5687083635570115925314081 := rfl
  have hBridge15 : (q11EdgeS001G029082P05LogP5 * (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321) (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321 : Int) * 33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 = (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321 : Int) * 33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 := rfl
  have hBridge19 : (q11EdgeS001G029082P05LogP5 * (q11EdgeS001G029082P05LogY ^ 2)) = q11EdgeS001G029082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05LogY ^ 2) 5 q11EdgeS001G029082P05LogP5 q11EdgeS001G029082P05LogP6 q11EdgeS001G029082P05LogP5_exact hBridge19
def q11EdgeS001G029082P05LogPositive : QI := ⟨((933742229543 : Rat) / 1099511627776), ((933742229545 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P05LogPositive_exact : logPos q11EdgeS001G029082P05LogArgument q11EdgeS001G029082P05LogK = q11EdgeS001G029082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P05LogArgument q11EdgeS001G029082P05LogK q11EdgeS001G029082P05LogDown q11EdgeS001G029082P05LogUp q11EdgeS001G029082P05LogY q11EdgeS001G029082P05LogH0 q11EdgeS001G029082P05LogP6 q11EdgeS001G029082P05LogPositive
    q11EdgeS001G029082P05LogDown_exact q11EdgeS001G029082P05LogUp_exact q11EdgeS001G029082P05LogY_exact q11EdgeS001G029082P05LogH0_exact q11EdgeS001G029082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05LogDown = N3.frac (1285249080465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P05LogUp = N3.frac (642624540233) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082P05LogY = N3.frac (185737452689) (2384760708241) := rfl
  have hBridge7 : q11EdgeS001G029082P05LogH0 = N3.frac (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548) (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465) := rfl
  have hBridge8 : q11EdgeS001G029082P05LogP6 = N3.frac (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321) (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1285249080465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285249080464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2384760708241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384760708240 rfl
  have hInt15 : (0 : Int) * 2384760708241 ≤ (185737452689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185737452689 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G029082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185737452689 : Int) * (20655313411745646427500428965250515123437775585099957832100568512667539822426719138083334030399264582959915958243670749599757548 : Int) * (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) = (3836465297590574180229582793460422777772402837772902711175674349611590274954006207079244112610667093257910705877699895387478133257520646572 : Int) * 2384760708241 * 20613479922927619939588998755206501830951794188038035203014792860040689413546701903261638783993187631771644977619153964308999465 := rfl
  have hBridge21 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0) = N3.frac (3836465297590574180229582793460422777772402837772902711175674349611590274954006207079244112610667093257910705877699895387478133257520646572) (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3836465297590574180229582793460422777772402837772902711175674349611590274954006207079244112610667093257910705877699895387478133257520646572 : Int) * (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) = (7672930595181148360459165586920845555544805675545805422351348699223180549908012414158488225221334186515821411755399790774956266515041293144 : Int) * 1 * 49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) = N3.frac (7672930595181148360459165586920845555544805675545805422351348699223180549908012414158488225221334186515821411755399790774956266515041293144) (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80683085524542639784443170041053020017427073111852007336917202759949148243827987629570332437120509490237577715269964257630591916527649682447762089586395036483921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185737452689 : Int) * (1685752533483600641948820236397188926628616070836461372978502600130589877095642188318288467465288717993768062385130354714034797862320321 : Int) * (80683085524542639784443170041053020017427073111852007336917202759949148243827987629570332437120509490237577715269964257630591916527649682447762089586395036483921 : Int) = (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * 2384760708241 * 33832780473833997641598670875714436811485697222534058249959431452402529798725188467872711200491309877334314095396608052735498766787965075635531020481 := rfl
  have hBridge31 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) = N3.frac (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169) (80683085524542639784443170041053020017427073111852007336917202759949148243827987629570332437120509490237577715269964257630591916527649682447762089586395036483921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2384760708241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185737452689 : Int) * (185737452689 : Int) * (5687083635570115925314081 : Int) = (34498401331398513330721 : Int) * 2384760708241 * 2384760708241 := rfl
  have hBridge36 : (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) = N3.frac (34498401331398513330721) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G029082P05LogY ^ 2) = (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogY) := pow_two q11EdgeS001G029082P05LogY
  have hBridge38 : (q11EdgeS001G029082P05LogY ^ 2) = N3.frac (34498401331398513330721) (5687083635570115925314081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5687083635570115925314081 - (34498401331398513330721 : Int) * 1) * (5687083635570115925314081 : Int) = (5652585234238717411983360 : Int) * 1 * 5687083635570115925314081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2)) = N3.frac (5652585234238717411983360) (5687083635570115925314081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80683085524542639784443170041053020017427073111852007336917202759949148243827987629570332437120509490237577715269964257630591916527649682447762089586395036483921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5687083635570115925314081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80193654096512974581325017553720063230812707858053352504104366449038776808935186172501954292632807165704562303721604281258823644777806665033723074059249133813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5652585234238717411983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * 5687083635570115925314081 * (80193654096512974581325017553720063230812707858053352504104366449038776808935186172501954292632807165704562303721604281258823644777806665033723074059249133813760 : Int) = (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * 80683085524542639784443170041053020017427073111852007336917202759949148243827987629570332437120509490237577715269964257630591916527649682447762089586395036483921 * (5652585234238717411983360 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))) = N3.frac (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169) (80193654096512974581325017553720063230812707858053352504104366449038776808935186172501954292632807165704562303721604281258823644777806665033723074059249133813760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80193654096512974581325017553720063230812707858053352504104366449038776808935186172501954292632807165704562303721604281258823644777806665033723074059249133813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * (40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 : Int) = (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * 1 * 80193654096512974581325017553720063230812707858053352504104366449038776808935186172501954292632807165704562303721604281258823644777806665033723074059249133813760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2)))) = N3.frac (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169) (40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G029082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G029082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G029082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G029082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642624540233 : Int) * 1099511627776 - (1285249080465 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G029082P05LogUp - q11EdgeS001G029082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285249080465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1285249080465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1285249080465 : Int) = (1 : Int) * 1099511627776 * (1285249080465 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G029082P05LogUp - q11EdgeS001G029082P05LogDown) / q11EdgeS001G029082P05LogDown) = N3.frac (1) (1285249080465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7672930595181148360459165586920845555544805675545805422351348699223180549908012414158488225221334186515821411755399790774956266515041293144 : Int) * 40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 - (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * 49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065) * (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) = (68844276485170290598969908132057139629330569926957601794295357809041273572318995768818432104289093523766413858932666629370991367067321538549681223601401993195909 : Int) * 49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 * 40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) = N3.frac (68844276485170290598969908132057139629330569926957601794295357809041273572318995768818432104289093523766413858932666629370991367067321538549681223601401993195909) (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G029082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((68844276485170290598969908132057139629330569926957601794295357809041273572318995768818432104289093523766413858932666629370991367067321538549681223601401993195909 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680) * (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 : Int) = (35721521881299630357114705901750920572218129276780339776682940748288755947564817976281328335930821266246986046935877663006911097881719043659590763076541086792772177115878385781 : Int) * 441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogK : Rat) * L2.lo)) = N3.frac (35721521881299630357114705901750920572218129276780339776682940748288755947564817976281328335930821266246986046935877663006911097881719043659590763076541086792772177115878385781) (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7672930595181148360459165586920845555544805675545805422351348699223180549908012414158488225221334186515821411755399790774956266515041293144 : Int) * 40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 + (313107381433272162591339027417188674072277269730532316919770609705818922518714165680840532699288379008092958484097349755795826392252398957500793169 : Int) * 49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065) * (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) = (68844276485177178961361440119634149087933748077787191894229429520013508525732523785113843815934072015485798203270844674457641508761949046730310776378467010645627 : Int) * 49158216980312505021314734305918324692588663962995252360987647639310544473927543770551928374441908150862949590408664201892752400323490091065 * 40096827048256487290662508776860031615406353929026676252052183224519388404467593086250977146316403582852281151860802140629411822388903332516861537029624566906880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) = N3.frac (68844276485177178961361440119634149087933748077787191894229429520013508525732523785113843815934072015485798203270844674457641508761949046730310776378467010645627) (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285249080465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((68844276485177178961361440119634149087933748077787191894229429520013508525732523785113843815934072015485798203270844674457641508761949046730310776378467010645627 : Int) * 1285249080465 + (1 : Int) * 441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680) * (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) = (68844276485520353762444546187831951863123038279268176381322496065740425577255872740548059150810523059428137149724856127684554923705929237789717835292729135238779 : Int) * 441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 * 1285249080465 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogUp - q11EdgeS001G029082P05LogDown) / q11EdgeS001G029082P05LogDown)) = N3.frac (68844276485520353762444546187831951863123038279268176381322496065740425577255872740548059150810523059428137149724856127684554923705929237789717835292729135238779) (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G029082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((68844276485520353762444546187831951863123038279268176381322496065740425577255872740548059150810523059428137149724856127684554923705929237789717835292729135238779 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680) * (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 : Int) = (35721521881333014981969337626423775338490650863089394621996643155164218045086547539727310345720342775380371136753084039819363285353974418833823259503848700041650224764053231499 : Int) * 441065097530821360197287596545460347769469893219293438772574015469713272449143523948760748609480439411375092670468823546923530046277936657685476907325870235975680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogUp - q11EdgeS001G029082P05LogDown) / q11EdgeS001G029082P05LogDown)) + ((q11EdgeS001G029082P05LogK : Rat) * L2.hi)) = N3.frac (35721521881333014981969337626423775338490650863089394621996643155164218045086547539727310345720342775380371136753084039819363285353974418833823259503848700041650224764053231499) (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933742229543 : Int) * 42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 ≤ (35721521881299630357114705901750920572218129276780339776682940748288755947564817976281328335930821266246986046935877663006911097881719043659590763076541086792772177115878385781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29934630095420443480878785092038124217094080629419456314746376496693408022558284021132724644584713707562741387845143005202051574822973792436788993058541028202820926122603053056 rfl
  have hInt114 : (35721521881299630357114705901750920572218129276780339776682940748288755947564817976281328335930821266246986046935877663006911097881719043659590763076541086792772177115878385781 : Int) * 1099511627776 < ((933742229543 : Int)+1) * 42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12128615442415761066744620035054270398982378608565528919759659829687633737804677170880133613613112621799659875436567004079443523889750574484204516932710939797179073877396946943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogK : Rat) * L2.lo))) = N3.frac (933742229543) 1099511627776 := root129_rdn_cert (933742229543 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933742229545 : Int)-1) * 42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 < (35721521881333014981969337626423775338490650863089394621996643155164218045086547539727310345720342775380371136753084039819363285353974418833823259503848700041650224764053231499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24578167774191473901316185110085962983784190170363289821128725128620494097548870259608628041799178588164885786549959909711978871896201183780893783418655035560434096978446516223 rfl
  have hInt118 : (35721521881333014981969337626423775338490650863089394621996643155164218045086547539727310345720342775380371136753084039819363285353974418833823259503848700041650224764053231499 : Int) * 1099511627776 ≤ (933742229545 : Int) * 42063245537836204547623405127092394616076459237984985234506036326381041760362961192012858258197826329362401263281710009281495098712724366920993509991251968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17485077763644730646307220017006431632292269067621695413377311197760547662814090932404230216398647741197515476731750099569516226816523183140099726572596932439565903021553483776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogUp - q11EdgeS001G029082P05LogDown) / q11EdgeS001G029082P05LogDown)) + ((q11EdgeS001G029082P05LogK : Rat) * L2.hi))) = N3.frac (933742229545) 1099511627776 := root129_rup_cert (933742229545 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G029082P05LogPositive.lo = N3.frac (933742229543) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G029082P05LogPositive.hi = N3.frac (933742229545) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933742229543 : Int) * 1099511627776 = (933742229543 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogK : Rat) * L2.lo))) = q11EdgeS001G029082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933742229545 : Int) * 1099511627776 = (933742229545 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P05LogY * q11EdgeS001G029082P05LogP6) / ((1 : Rat) - (q11EdgeS001G029082P05LogY ^ 2))))) + ((q11EdgeS001G029082P05LogUp - q11EdgeS001G029082P05LogDown) / q11EdgeS001G029082P05LogDown)) + ((q11EdgeS001G029082P05LogK : Rat) * L2.hi))) = q11EdgeS001G029082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G029082P05LogValue : QI := ⟨((933742229543 : Rat) / 1099511627776), ((933742229545 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082P05LogValue_exact : logI q11EdgeS001G029082P05LogArgument = q11EdgeS001G029082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P05LogArgument q11EdgeS001G029082P05LogK q11EdgeS001G029082P05LogPositive q11EdgeS001G029082P05LogValue q11EdgeS001G029082P05LogK_exact q11EdgeS001G029082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05LogArgument = N3.frac (91843152240064087828578094224632584249) (39285230915302056574810383319506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39285230915302056574810383319506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39285230915302056574810383319506249999 rfl
  have hInt7 : (0 : Int) * 39285230915302056574810383319506250000 < (91843152240064087828578094224632584249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91843152240064087828578094224632584248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P05LogPositive.lo = N3.frac (933742229543) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082P05LogPositive.hi = N3.frac (933742229545) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082P05LogValue.lo = N3.frac (933742229543) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082P05LogValue.hi = N3.frac (933742229545) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (933742229543 : Int) * 1099511627776 = (933742229543 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082P05LogPositive.lo = q11EdgeS001G029082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (933742229545 : Int) * 1099511627776 = (933742229545 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082P05LogPositive.hi = q11EdgeS001G029082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P05AtanMagnitude : Rat := ((9553008467190441557 : Rat) / 763663188750000000)
def q11EdgeS001G029082P05AtanReduced : Rat := ((763663188750000000 : Rat) / 9553008467190441557)
def q11EdgeS001G029082P05AtanRatio : Rat := ((763663188750000000 : Rat) / 9553008467190441557)
def q11EdgeS001G029082P05AtanDown : Rat := ((43947231839 : Rat) / 549755813888)
def q11EdgeS001G029082P05AtanUp : Rat := ((87894463679 : Rat) / 1099511627776)
def q11EdgeS001G029082P05AtanIndex : Nat := 0
theorem q11EdgeS001G029082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P05AtanArgument = q11EdgeS001G029082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P05AtanArgument = N3.frac (9553008467190441557) (763663188750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (763663188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763663188749999999 rfl
  have hInt5 : (0 : Int) * 763663188750000000 ≤ (9553008467190441557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9553008467190441557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P05AtanMagnitude = N3.frac (9553008467190441557) (763663188750000000) := rfl
  have hInt8 : (763663188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (763663188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9553008467190441557 : Int) * 763663188750000000 = (9553008467190441557 : Int) * 763663188750000000 := rfl
  have hBridge11 : q11EdgeS001G029082P05AtanArgument = q11EdgeS001G029082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P05AtanMagnitude = q11EdgeS001G029082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P05AtanMagnitude = N3.frac (9553008467190441557) (763663188750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (763663188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763663188749999999 rfl
  have hInt5 : (1 : Int) * 763663188750000000 < (9553008467190441557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8789345278440441556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (763663188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 763663188750000000 * (9553008467190441557 : Int) = (763663188750000000 : Int) * 1 * (9553008467190441557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P05AtanMagnitude) = N3.frac (763663188750000000) (9553008467190441557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P05AtanReduced = N3.frac (763663188750000000) (9553008467190441557) := rfl
  have hInt14 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (763663188750000000 : Int) * 9553008467190441557 = (763663188750000000 : Int) * 9553008467190441557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P05AtanMagnitude) = q11EdgeS001G029082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P05AtanIndex_exact : atIdx q11EdgeS001G029082P05AtanReduced = q11EdgeS001G029082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P05AtanReduced = N3.frac (763663188750000000) (9553008467190441557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9553008467190441557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9553008467190441556 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (763663188750000000 : Int) * 8 < (1 : Int) * 9553008467190441557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3443702957190441556 rfl
  have hBridge13 : q11EdgeS001G029082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P05AtanIndex]
theorem q11EdgeS001G029082P05AtanRatio_exact : (q11EdgeS001G029082P05AtanReduced - (q11EdgeS001G029082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P05AtanReduced * ((q11EdgeS001G029082P05AtanIndex : Rat) / 4)) = q11EdgeS001G029082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P05AtanReduced = N3.frac (763663188750000000) (9553008467190441557) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((763663188750000000 : Int) * 1 - (0 : Int) * 9553008467190441557) * (9553008467190441557 : Int) = (763663188750000000 : Int) * 9553008467190441557 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P05AtanReduced - ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (763663188750000000) (9553008467190441557) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (763663188750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9553008467190441557 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P05AtanReduced * ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P05AtanReduced * ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (763663188750000000 : Int) * 1 * (9553008467190441557 : Int) = (763663188750000000 : Int) * 9553008467190441557 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P05AtanReduced - ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P05AtanReduced * ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (763663188750000000) (9553008467190441557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P05AtanRatio = N3.frac (763663188750000000) (9553008467190441557) := rfl
  have hInt35 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9553008467190441557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (763663188750000000 : Int) * 9553008467190441557 = (763663188750000000 : Int) * 9553008467190441557 := rfl
  have hBridge38 : ((q11EdgeS001G029082P05AtanReduced - ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P05AtanReduced * ((q11EdgeS001G029082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P05AtanDown_exact : rdn q11EdgeS001G029082P05AtanRatio = q11EdgeS001G029082P05AtanDown := by
  have hBridge1 : q11EdgeS001G029082P05AtanRatio = N3.frac (763663188750000000) (9553008467190441557) := rfl
  have hInt2 : 0 < (9553008467190441557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87894463678 : Int) * 9553008467190441557 ≤ (763663188750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26510579481733354 rfl
  have hInt4 : (763663188750000000 : Int) * 1099511627776 < ((87894463678 : Int)+1) * 9553008467190441557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526497887708708202 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P05AtanRatio) = N3.frac (87894463678) 1099511627776 := root129_rdn_cert (87894463678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87894463678 : Int) * 549755813888 = (43947231839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P05AtanRatio) = q11EdgeS001G029082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P05AtanUp_exact : rup q11EdgeS001G029082P05AtanRatio = q11EdgeS001G029082P05AtanUp := by
  have hBridge1 : q11EdgeS001G029082P05AtanRatio = N3.frac (763663188750000000) (9553008467190441557) := rfl
  have hInt2 : 0 < (9553008467190441557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87894463679 : Int)-1) * 9553008467190441557 < (763663188750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26510579481733353 rfl
  have hInt4 : (763663188750000000 : Int) * 1099511627776 ≤ (87894463679 : Int) * 9553008467190441557 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526497887708708203 rfl
  have hBridge5 : (rup q11EdgeS001G029082P05AtanRatio) = N3.frac (87894463679) 1099511627776 := root129_rup_cert (87894463679 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P05AtanUp = N3.frac (87894463679) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87894463679 : Int) * 1099511627776 = (87894463679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P05AtanRatio) = q11EdgeS001G029082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P05AtanH0 : Rat := ((1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G029082P05AtanH1 : Rat := ((1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G029082P05AtanH2 : Rat := ((2720677976497657416754486147362155647909448096500839139923361711870739731 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G029082P05AtanH3 : Rat := ((8998330133073114148579449683081530277079942295999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G029082P05AtanH4 : Rat := ((3307163771263432892544695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G029082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P05AtanP1 : Rat := ((1931359186310815321921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G029082P05AtanP2 : Rat := ((3730148306547174650379947196952854863130241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G029082P05AtanP3 : Rat := ((7204256198151616950070182489960701361815246844287642250165312961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G029082P05AtanP4 : Rat := ((13914006388836754826701204684184697308304939371983998530971830091699422309440928718081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G029082P05AtanP5 : Rat := ((26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G029082P05AtanP6 : Rat := ((51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G029082P05AtanH6_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 6 0 = q11EdgeS001G029082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P05AtanH5_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 5 1 = q11EdgeS001G029082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1931359186310815321921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH6)) = q11EdgeS001G029082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P05AtanDown ^ 2) 5 0 q11EdgeS001G029082P05AtanH6 q11EdgeS001G029082P05AtanH5 q11EdgeS001G029082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_682908151879e991 : q11EdgeS001G029082P05AtanH4 = N3.frac (3307163771263432892544695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanH4_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 4 2 = q11EdgeS001G029082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH4 = N3.frac (3307163771263432892544695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_682908151879e991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1931359186310815321921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1931359186310815321921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH5) = N3.frac (-1931359186310815321921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1931359186310815321921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307163771263432892544695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH5)) = N3.frac (3307163771263432892544695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307163771263432892544695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307163771263432892544695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH5)) = q11EdgeS001G029082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P05AtanDown ^ 2) 4 1 q11EdgeS001G029082P05AtanH5 q11EdgeS001G029082P05AtanH4 q11EdgeS001G029082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3de0a0e8aa591b19 : q11EdgeS001G029082P05AtanH3 = N3.frac (8998330133073114148579449683081530277079942295999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanH3_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 3 3 = q11EdgeS001G029082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH3 = N3.frac (8998330133073114148579449683081530277079942295999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3de0a0e8aa591b19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P05AtanH4 = N3.frac (3307163771263432892544695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_682908151879e991
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1931359186310815321921 : Int) * (3307163771263432892544695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6387321130263951115121459907210129577305759095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH4) = N3.frac (-6387321130263951115121459907210129577305759095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6387321130263951115121459907210129577305759095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8998330133073114148579449683081530277079942295999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH4)) = N3.frac (8998330133073114148579449683081530277079942295999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8998330133073114148579449683081530277079942295999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8998330133073114148579449683081530277079942295999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH4)) = q11EdgeS001G029082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P05AtanDown ^ 2) 3 2 q11EdgeS001G029082P05AtanH4 q11EdgeS001G029082P05AtanH3 q11EdgeS001G029082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d23f278042d00a8 : q11EdgeS001G029082P05AtanH2 = N3.frac (2720677976497657416754486147362155647909448096500839139923361711870739731) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanH2_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 2 4 = q11EdgeS001G029082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH2 = N3.frac (2720677976497657416754486147362155647909448096500839139923361711870739731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d23f278042d00a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P05AtanH3 = N3.frac (8998330133073114148579449683081530277079942295999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3de0a0e8aa591b19
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1931359186310815321921 : Int) * (8998330133073114148579449683081530277079942295999 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2482715366281168613935434819909286252238211295726787184199576150756297 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH3) = N3.frac (-2482715366281168613935434819909286252238211295726787184199576150756297) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2482715366281168613935434819909286252238211295726787184199576150756297 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720677976497657416754486147362155647909448096500839139923361711870739731 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH3)) = N3.frac (2720677976497657416754486147362155647909448096500839139923361711870739731) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720677976497657416754486147362155647909448096500839139923361711870739731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720677976497657416754486147362155647909448096500839139923361711870739731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH3)) = q11EdgeS001G029082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P05AtanDown ^ 2) 2 3 q11EdgeS001G029082P05AtanH3 q11EdgeS001G029082P05AtanH2 q11EdgeS001G029082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22dc6ebf619fdad7 : q11EdgeS001G029082P05AtanH1 = N3.frac (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanH1_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 1 5 = q11EdgeS001G029082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH1 = N3.frac (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_22dc6ebf619fdad7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P05AtanH2 = N3.frac (2720677976497657416754486147362155647909448096500839139923361711870739731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d23f278042d00a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1931359186310815321921 : Int) * (2720677976497657416754486147362155647909448096500839139923361711870739731 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5254606402902271160438301389508567850264997730044593570370672969144154857825648582631169943251 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH2) = N3.frac (-5254606402902271160438301389508567850264997730044593570370672969144154857825648582631169943251) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5254606402902271160438301389508567850264997730044593570370672969144154857825648582631169943251 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH2)) = N3.frac (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH2)) = q11EdgeS001G029082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P05AtanDown ^ 2) 1 4 q11EdgeS001G029082P05AtanH2 q11EdgeS001G029082P05AtanH1 q11EdgeS001G029082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_accc75f1cc637e5c : q11EdgeS001G029082P05AtanH0 = N3.frac (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanH0_exact : hsum (-q11EdgeS001G029082P05AtanDown ^ 2) 0 6 = q11EdgeS001G029082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge8 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (-1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P05AtanH0 = N3.frac (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_accc75f1cc637e5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P05AtanH1 = N3.frac (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_22dc6ebf619fdad7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1931359186310815321921 : Int) * (1371455787842996805383228032665085568514759401445141762059558488322520902774227830924356112652589 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2648773734469708478044391441490983680973963021115862462425987574921997331773110258982633214557779895986312591269103469 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH1) = N3.frac (-2648773734469708478044391441490983680973963021115862462425987574921997331773110258982633214557779895986312591269103469) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2648773734469708478044391441490983680973963021115862462425987574921997331773110258982633214557779895986312591269103469 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH1)) = N3.frac (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P05AtanDown ^ 2)) * q11EdgeS001G029082P05AtanH1)) = q11EdgeS001G029082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P05AtanDown ^ 2) 0 5 q11EdgeS001G029082P05AtanH1 q11EdgeS001G029082P05AtanH0 q11EdgeS001G029082P05AtanH1_exact hBridge33
theorem q11EdgeS001G029082P05AtanP0_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d8c30e9f2b366b6 : q11EdgeS001G029082P05AtanP1 = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanP1_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP1 = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d8c30e9f2b366b6
  have hBridge2 : q11EdgeS001G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge10 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1931359186310815321921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05AtanP0 * (q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1931359186310815321921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1931359186310815321921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P05AtanP0 * (q11EdgeS001G029082P05AtanDown ^ 2)) = q11EdgeS001G029082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05AtanDown ^ 2) 0 q11EdgeS001G029082P05AtanP0 q11EdgeS001G029082P05AtanP1 q11EdgeS001G029082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab09db2671560a29 : q11EdgeS001G029082P05AtanP2 = N3.frac (3730148306547174650379947196952854863130241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanP2_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP2 = N3.frac (3730148306547174650379947196952854863130241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab09db2671560a29
  have hBridge2 : q11EdgeS001G029082P05AtanP1 = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d8c30e9f2b366b6
  have hBridge3 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge10 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1931359186310815321921 : Int) * (1931359186310815321921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3730148306547174650379947196952854863130241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05AtanP1 * (q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (3730148306547174650379947196952854863130241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3730148306547174650379947196952854863130241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3730148306547174650379947196952854863130241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P05AtanP1 * (q11EdgeS001G029082P05AtanDown ^ 2)) = q11EdgeS001G029082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05AtanDown ^ 2) 1 q11EdgeS001G029082P05AtanP1 q11EdgeS001G029082P05AtanP2 q11EdgeS001G029082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_10cf1a3f25f911a2 : q11EdgeS001G029082P05AtanP3 = N3.frac (7204256198151616950070182489960701361815246844287642250165312961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanP3_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP3 = N3.frac (7204256198151616950070182489960701361815246844287642250165312961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10cf1a3f25f911a2
  have hBridge2 : q11EdgeS001G029082P05AtanP2 = N3.frac (3730148306547174650379947196952854863130241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab09db2671560a29
  have hBridge3 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge10 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3730148306547174650379947196952854863130241 : Int) * (1931359186310815321921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7204256198151616950070182489960701361815246844287642250165312961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05AtanP2 * (q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (7204256198151616950070182489960701361815246844287642250165312961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7204256198151616950070182489960701361815246844287642250165312961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7204256198151616950070182489960701361815246844287642250165312961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P05AtanP2 * (q11EdgeS001G029082P05AtanDown ^ 2)) = q11EdgeS001G029082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05AtanDown ^ 2) 2 q11EdgeS001G029082P05AtanP2 q11EdgeS001G029082P05AtanP3 q11EdgeS001G029082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e03642b0c7289966 : q11EdgeS001G029082P05AtanP4 = N3.frac (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanP4_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP4 = N3.frac (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e03642b0c7289966
  have hBridge2 : q11EdgeS001G029082P05AtanP3 = N3.frac (7204256198151616950070182489960701361815246844287642250165312961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10cf1a3f25f911a2
  have hBridge3 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge10 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7204256198151616950070182489960701361815246844287642250165312961 : Int) * (1931359186310815321921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05AtanP3 * (q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P05AtanP3 * (q11EdgeS001G029082P05AtanDown ^ 2)) = q11EdgeS001G029082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05AtanDown ^ 2) 3 q11EdgeS001G029082P05AtanP3 q11EdgeS001G029082P05AtanP4 q11EdgeS001G029082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aab04e9403fd51b0 : q11EdgeS001G029082P05AtanP5 = N3.frac (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanP5_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP5 = N3.frac (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aab04e9403fd51b0
  have hBridge2 : q11EdgeS001G029082P05AtanP4 = N3.frac (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e03642b0c7289966
  have hBridge3 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge10 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13914006388836754826701204684184697308304939371983998530971830091699422309440928718081 : Int) * (1931359186310815321921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05AtanP4 * (q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P05AtanP4 * (q11EdgeS001G029082P05AtanDown ^ 2)) = q11EdgeS001G029082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05AtanDown ^ 2) 4 q11EdgeS001G029082P05AtanP4 q11EdgeS001G029082P05AtanP5 q11EdgeS001G029082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e525b92e8080848 : q11EdgeS001G029082P05AtanP6 = N3.frac (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanP6_exact : (q11EdgeS001G029082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P05AtanP6 = N3.frac (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6e525b92e8080848
  have hBridge2 : q11EdgeS001G029082P05AtanP5 = N3.frac (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aab04e9403fd51b0
  have hBridge3 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43947231839 : Int) * (43947231839 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1931359186310815321921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P05AtanDown ^ 2) = (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanDown) := pow_two q11EdgeS001G029082P05AtanDown
  have hBridge10 : (q11EdgeS001G029082P05AtanDown ^ 2) = N3.frac (1931359186310815321921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26872944057467240663936356396244429567417598576557108525540543626699702087166143099115555179109559868353601 : Int) * (1931359186310815321921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P05AtanP5 * (q11EdgeS001G029082P05AtanDown ^ 2)) = N3.frac (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P05AtanP5 * (q11EdgeS001G029082P05AtanDown ^ 2)) = q11EdgeS001G029082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P05AtanDown ^ 2) 5 q11EdgeS001G029082P05AtanP5 q11EdgeS001G029082P05AtanP6 q11EdgeS001G029082P05AtanP5_exact hBridge19
def q11EdgeS001G029082P05AtanSeries : QI := ⟨((215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Rat) / (6435 * 2 ^ 507)), ((215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G029082P05AtanShifted : QI := ⟨((215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Rat) / (6435 * 2 ^ 507)), ((215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G029082P05AtanPositive : QI := ⟨((76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603 : Rat) / (122737884521484375 * 2 ^ 507)), ((76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G029082P05AtanValue : QI := ⟨((819700436411 : Rat) / 549755813888), ((204925109103 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8f528881a22a6d16 : q11EdgeS001G029082P05AtanSeries.lo = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08dcea77c606b0d5 : q11EdgeS001G029082P05AtanSeries.hi = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanSeries_exact : atser q11EdgeS001G029082P05AtanRatio = q11EdgeS001G029082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P05AtanRatio q11EdgeS001G029082P05AtanDown q11EdgeS001G029082P05AtanUp q11EdgeS001G029082P05AtanH0 q11EdgeS001G029082P05AtanP6 q11EdgeS001G029082P05AtanSeries
    q11EdgeS001G029082P05AtanDown_exact q11EdgeS001G029082P05AtanUp_exact q11EdgeS001G029082P05AtanH0_exact q11EdgeS001G029082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05AtanDown = N3.frac (43947231839) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082P05AtanUp = N3.frac (87894463679) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P05AtanH0 = N3.frac (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_accc75f1cc637e5c
  have hBridge7 : q11EdgeS001G029082P05AtanP6 = N3.frac (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6e525b92e8080848
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (43947231839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43947231839 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (43947231839 : Int) * (1245606782567307392966955598931058701663952177067229487978175947471582468389258521910621321740196347604767662141650827411 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (54740970053716321620697475772242337339744041394582313397594161735867120602510633159712536463053019813567756789869152170417393138829 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanH0) = N3.frac (54740970053716321620697475772242337339744041394582313397594161735867120602510633159712536463053019813567756789869152170417393138829) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43947231839 : Int) * (51901307368605989908552925176129495334716485120294007478614993599067042207381715937684676340626677645535254652139732875074587521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) = N3.frac (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) / (13 : Rat)) = N3.frac (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((54740970053716321620697475772242337339744041394582313397594161735867120602510633159712536463053019813567756789869152170417393138829 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanH0) - ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) / (13 : Rat))) = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((54740970053716321620697475772242337339744041394582313397594161735867120602510633159712536463053019813567756789869152170417393138829 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2280918787675326468755269811716982840160854276916754550505092958319700317991802587483069748019198737036656499445488138084432922202683281119 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215077759288239973960825747230749516464497862887940224758712282750402493604683750480221398541064388129036347008770373562086644428927208699194568325192204593 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanH0) + ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) / (13 : Rat))) = N3.frac (215077759288239973960825747230749516464497862887940224758712282750402493604683750480221398541064388129036347008770373562086644428927208699194568325192204593) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((87894463679 : Int) * 549755813888 - (43947231839 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G029082P05AtanUp - q11EdgeS001G029082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((215077759288239973960825747230749516464497862887940224758712282750402493604683750480221398541064388129036347008770373562086644428927208699194568325192204593 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanH0) + ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P05AtanUp - q11EdgeS001G029082P05AtanDown)) = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P05AtanSeries.lo = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f528881a22a6d16
  have hBridge52 : q11EdgeS001G029082P05AtanSeries.hi = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08dcea77c606b0d5
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanH0) - ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) / (13 : Rat))) = q11EdgeS001G029082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanH0) + ((q11EdgeS001G029082P05AtanDown * q11EdgeS001G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P05AtanUp - q11EdgeS001G029082P05AtanDown)) = q11EdgeS001G029082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2240cdbe51316a5a : q11EdgeS001G029082P05AtanShifted.lo = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_102b1d8de0e088c0 : q11EdgeS001G029082P05AtanShifted.hi = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanShifted_exact : atanS q11EdgeS001G029082P05AtanReduced = q11EdgeS001G029082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P05AtanReduced q11EdgeS001G029082P05AtanRatio q11EdgeS001G029082P05AtanIndex q11EdgeS001G029082P05AtanSeries q11EdgeS001G029082P05AtanShifted
    q11EdgeS001G029082P05AtanIndex_exact q11EdgeS001G029082P05AtanRatio_exact q11EdgeS001G029082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05AtanSeries.lo = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f528881a22a6d16
  have hBridge5 : q11EdgeS001G029082P05AtanSeries.hi = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08dcea77c606b0d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P05AtanSeries.lo) = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P05AtanSeries.hi) = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P05AtanShifted.lo = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2240cdbe51316a5a
  have hBridge17 : q11EdgeS001G029082P05AtanShifted.hi = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_102b1d8de0e088c0
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P05AtanSeries.lo) = q11EdgeS001G029082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P05AtanSeries.hi) = q11EdgeS001G029082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2c5ba82312d66eca : q11EdgeS001G029082P05AtanPositive.lo = N3.frac (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79c33613ab5c39d2 : q11EdgeS001G029082P05AtanPositive.hi = N3.frac (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P05AtanPositive_exact : atanP q11EdgeS001G029082P05AtanMagnitude = q11EdgeS001G029082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P05AtanMagnitude q11EdgeS001G029082P05AtanReduced q11EdgeS001G029082P05AtanShifted q11EdgeS001G029082P05AtanPositive
    q11EdgeS001G029082P05AtanReduced_exact q11EdgeS001G029082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05AtanMagnitude = N3.frac (9553008467190441557) (763663188750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (763663188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763663188749999999 rfl
  have hInt7 : (1 : Int) * 763663188750000000 < (9553008467190441557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8789345278440441556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P05AtanShifted.lo = N3.frac (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2240cdbe51316a5a
  have hBridge24 : q11EdgeS001G029082P05AtanShifted.hi = N3.frac (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_102b1d8de0e088c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (215077759290692177564498038491606520636094423578552069124929212603402820147065252816562364332748246743930581729768113589157720065930652024816665507314516273 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P05AtanShifted.hi) = N3.frac (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (215077759288237715851225948657545448747384263074928465512978135163397493562655013976906586656502779889985808002020707272152193395670505110601587668743896783 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P05AtanShifted.lo) = N3.frac (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P05AtanPositive.lo = N3.frac (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c5ba82312d66eca
  have hBridge46 : q11EdgeS001G029082P05AtanPositive.hi = N3.frac (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79c33613ab5c39d2
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P05AtanShifted.hi) = q11EdgeS001G029082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P05AtanShifted.lo) = q11EdgeS001G029082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P05AtanValue_exact : atanI q11EdgeS001G029082P05AtanArgument = q11EdgeS001G029082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P05AtanArgument q11EdgeS001G029082P05AtanMagnitude q11EdgeS001G029082P05AtanPositive q11EdgeS001G029082P05AtanValue
    q11EdgeS001G029082P05AtanMagnitude_exact q11EdgeS001G029082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05AtanArgument = N3.frac (9553008467190441557) (763663188750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (763663188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763663188749999999 rfl
  have hInt7 : (0 : Int) * 763663188750000000 ≤ (9553008467190441557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9553008467190441557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P05AtanPositive.lo = N3.frac (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c5ba82312d66eca
  have hBridge10 : q11EdgeS001G029082P05AtanPositive.hi = N3.frac (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79c33613ab5c39d2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1639400872822 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33957159707449501024968367543549953414660940279458686973523363527784683031104484769459412542696291956549074054109364611994638089955181937555670108465895106028751896444928 rfl
  have hInt13 : (76678175510391755315001116001201260104634456734747209576802544975054959477906802982938164473197441326401389708297934302523447732453870822218148829818250150933022355371603 : Int) * 1099511627776 < ((1639400872822 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17469277211036028597919512581170751039719166083546981777270044562299840845516806150154462076730449379549450878412239530935813682195141559266031734887704893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P05AtanPositive.lo) = N3.frac (1639400872822) 1099511627776 := root129_rdn_cert (1639400872822 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1639400872824 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34004515980803695633707968256166756674601407796581701178452351989692754288198538967829937810724947988381180038980474433305010189605479587654816570814143887170034410192895 rfl
  have hInt17 : (76678175510438570457189249655101798407364492153277452267088038750278292543195694317663027432169580275619682579315054854544774529751750810138136283048711155051957524744621 : Int) * 1099511627776 ≤ (1639400872824 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17421920937681833989179911868553947779778698566423967572341056100391769588422751951783936808701793347717344893541129709625441582544843909166885272539456112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G029082P05AtanPositive.hi) = N3.frac (1639400872824) 1099511627776 := root129_rup_cert (1639400872824 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P05AtanValue.lo = N3.frac (819700436411) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G029082P05AtanValue.hi = N3.frac (204925109103) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639400872822 : Int) * 549755813888 = (819700436411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P05AtanPositive.lo) = q11EdgeS001G029082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639400872824 : Int) * 137438953472 = (204925109103 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P05AtanPositive.hi) = q11EdgeS001G029082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P05 : EV := ⟨⟨((-764490781361 : Rat) / 1099511627776), ((-382245390679 : Rat) / 549755813888)⟩, ⟨((933742229543 : Rat) / 2199023255552), ((933742229545 : Rat) / 2199023255552)⟩, ⟨((819700436411 : Rat) / 549755813888), ((204925109103 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G029082P05AtU_exact : edge q11EdgeS001G029082P05U q11EdgeS001G029082Y = q11EdgeS001G029082P05 := by
  refine q11Edge082_exact q11EdgeS001G029082P05U q11EdgeS001G029082Y q11EdgeS001G029082P05LogArgument q11EdgeS001G029082P05AtanArgument q11EdgeS001G029082P05LogValue q11EdgeS001G029082P05AtanValue q11EdgeS001G029082P05
    q11EdgeS001G029082P05LogArgument_exact q11EdgeS001G029082P05AtanArgument_exact q11EdgeS001G029082P05LogValue_exact q11EdgeS001G029082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P05U = N3.frac (9553008467190441557) (6267793145541902500) := rfl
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
  have hInt17 : 0 < (6267793145541902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6267793145541902499 rfl
  have hInt18 : (0 : Int) * 6267793145541902500 ≤ (9553008467190441557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9553008467190441557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P05LogValue.lo = N3.frac (933742229543) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082P05LogValue.hi = N3.frac (933742229545) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (933742229543 : Int) * (2199023255552 : Int) = (933742229543 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) = N3.frac (933742229543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (933742229545 : Int) * (2199023255552 : Int) = (933742229545 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) = N3.frac (933742229545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P05AtanValue.lo = N3.frac (819700436411) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G029082P05AtanValue.hi = N3.frac (204925109103) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((933742229543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265281026009 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1265281026009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9553008467190441557 : Int) * (-1265281026009 : Int) * (13783022888036064990781767680000 : Int) = (-12087240354839386306838711456013 : Int) * 6267793145541902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) - (1 : Rat))) = N3.frac (-12087240354839386306838711456013) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1050535281100309831614464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (819700436411 : Int) * (1050535281100309831614464 : Int) = (190846051551643556578125 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.lo) = N3.frac (190846051551643556578125) (1050535281100309831614464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1050535281100309831614464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12087240354839386306838711456013 : Int) * 1050535281100309831614464 + (190846051551643556578125 : Int) * 13783022888036064990781767680000) * (13783022888036064990781767680000 : Int) = (-9583340158481822844533711456013 : Int) * 13783022888036064990781767680000 * 1050535281100309831614464 := rfl
  have hBridge57 : ((q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.lo)) = N3.frac (-9583340158481822844533711456013) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((933742229545 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265281026007 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1265281026007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6267793145541902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9553008467190441557 : Int) * (-1265281026007 : Int) * (13783022888036064990781767680000 : Int) = (-12087240354820280289904330572899 : Int) * 6267793145541902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) - (1 : Rat))) = N3.frac (-12087240354820280289904330572899) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10767986631278175774048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (204925109103 : Int) * (10767986631278175774048256 : Int) = (1956172028406732902390625 : Int) * 2507117258216761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.hi) = N3.frac (1956172028406732902390625) (10767986631278175774048256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10767986631278175774048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12087240354820280289904330572899 : Int) * 10767986631278175774048256 + (1956172028406732902390625 : Int) * 13783022888036064990781767680000) * (13783022888036064990781767680000 : Int) = (-9583340158459662174844330572899 : Int) * 13783022888036064990781767680000 * 10767986631278175774048256 := rfl
  have hBridge77 : ((q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.hi)) = N3.frac (-9583340158459662174844330572899) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-764490781361 : Int) * 13783022888036064990781767680000 ≤ (-9583340158481822844533711456013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7779294849607169208423559462912 rfl
  have hInt80 : (-9583340158481822844533711456013 : Int) * 1099511627776 < ((-764490781361 : Int)+1) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6003728038428895782358208217087 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.lo))) = N3.frac (-764490781361) 1099511627776 := root129_rdn_cert (-764490781361 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-764490781358 : Int)-1) * 13783022888036064990781767680000 < (-9583340158459662174844330572899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4579163076312478321190555877375 rfl
  have hInt84 : (-9583340158459662174844330572899 : Int) * 1099511627776 ≤ (-764490781358 : Int) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9203859811723586669591211802624 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.hi))) = N3.frac (-764490781358) 1099511627776 := root129_rup_cert (-764490781358 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P05.g.lo = N3.frac (-764490781361) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-764490781361 : Int) * 1099511627776 = (-764490781361 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.lo))) = q11EdgeS001G029082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P05.g.hi = N3.frac (-382245390679) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-764490781358 : Int) * 549755813888 = (-382245390679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P05AtanValue.hi))) = q11EdgeS001G029082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P05.l.lo = N3.frac (933742229543) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933742229543 : Int) * 2199023255552 = (933742229543 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.lo) = q11EdgeS001G029082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P05.l.hi = N3.frac (933742229545) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (933742229545 : Int) * 2199023255552 = (933742229545 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P05LogValue.hi) = q11EdgeS001G029082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P05.a.lo = N3.frac (819700436411) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819700436411 : Int) * 549755813888 = (819700436411 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G029082P05AtanValue.lo = q11EdgeS001G029082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P05.a.hi = N3.frac (204925109103) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204925109103 : Int) * 137438953472 = (204925109103 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G029082P05AtanValue.hi = q11EdgeS001G029082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P05_exact : edge (q11EdgeS001G029082X - pinnedEdge 5) q11EdgeS001G029082Y = q11EdgeS001G029082P05 := by
  rw [q11EdgeS001G029082P05U_exact]
  exact q11EdgeS001G029082P05AtU_exact

end Li2Lean.P0.Q11Data
end
