/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082P05U : Rat := ((930952992750365879653 : Rat) / 650528684402686422500)
def q11EdgeS003G032082P05LogArgument : Rat := ((950345333383442703723549746899420479400409 : Rat) / 423187569230689993149342334865848506250000)
def q11EdgeS003G032082P05AtanArgument : Rat := ((930952992750365879653 : Rat) / 289260883412500000000)
theorem q11EdgeS003G032082P05U_exact : q11EdgeS003G032082X - pinnedEdge 5 = q11EdgeS003G032082P05U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (28 : Int) * 1301057368805372845000) * (650528684402686422500 : Int) = (930952992750365879653 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 5) = N3.frac (930952992750365879653) (650528684402686422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P05U = N3.frac (930952992750365879653) (650528684402686422500) := rfl
  have hInt9 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (930952992750365879653 : Int) * 650528684402686422500 = (930952992750365879653 : Int) * 650528684402686422500 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 5) = q11EdgeS003G032082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P05LogArgument_exact : q11EdgeS003G032082P05U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P05LogArgument := by
  have hBridge1 : q11EdgeS003G032082P05U = N3.frac (930952992750365879653) (650528684402686422500) := rfl
  have hInt2 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930952992750365879653 : Int) * (930952992750365879653 : Int) * (423187569230689993149342334865848506250000 : Int) = (866673474710862786078393496899420479400409 : Int) * 650528684402686422500 * 650528684402686422500 := rfl
  have hBridge6 : (q11EdgeS003G032082P05U * q11EdgeS003G032082P05U) = N3.frac (866673474710862786078393496899420479400409) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05U ^ 2) = (q11EdgeS003G032082P05U * q11EdgeS003G032082P05U) := pow_two q11EdgeS003G032082P05U
  have hBridge8 : (q11EdgeS003G032082P05U ^ 2) = N3.frac (866673474710862786078393496899420479400409) (423187569230689993149342334865848506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((866673474710862786078393496899420479400409 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 423187569230689993149342334865848506250000) * (423187569230689993149342334865848506250000 : Int) = (950345333383442703723549746899420479400409 : Int) * 423187569230689993149342334865848506250000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P05U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (950345333383442703723549746899420479400409) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P05LogArgument = N3.frac (950345333383442703723549746899420479400409) (423187569230689993149342334865848506250000) := rfl
  have hInt23 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (950345333383442703723549746899420479400409 : Int) * 423187569230689993149342334865848506250000 = (950345333383442703723549746899420479400409 : Int) * 423187569230689993149342334865848506250000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P05U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P05AtanArgument_exact : q11EdgeS003G032082P05U / q11EdgeS003G032082Y = q11EdgeS003G032082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P05U = N3.frac (930952992750365879653) (650528684402686422500) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (930952992750365879653 : Int) * 260211473761074569 * (289260883412500000000 : Int) = (930952992750365879653 : Int) * 650528684402686422500 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P05U / q11EdgeS003G032082Y) = N3.frac (930952992750365879653) (289260883412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P05AtanArgument = N3.frac (930952992750365879653) (289260883412500000000) := rfl
  have hInt10 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (930952992750365879653 : Int) * 289260883412500000000 = (930952992750365879653 : Int) * 289260883412500000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P05U / q11EdgeS003G032082Y) = q11EdgeS003G032082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P05LogK : Int := 1
def q11EdgeS003G032082P05LogDown : Rat := ((4822568553 : Rat) / 4294967296)
def q11EdgeS003G032082P05LogUp : Rat := ((1234577549569 : Rat) / 1099511627776)
def q11EdgeS003G032082P05LogY : Rat := ((527601257 : Rat) / 9117535849)
theorem q11EdgeS003G032082P05LogK_exact : logRed q11EdgeS003G032082P05LogArgument = q11EdgeS003G032082P05LogK := by
  have hBridge1 : q11EdgeS003G032082P05LogArgument = N3.frac (950345333383442703723549746899420479400409) (423187569230689993149342334865848506250000) := rfl
  have hInt2 : (423187569230689993149342334865848506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (57447818945829586867292387371978294800489 : Int) * 950345333383442703723549746899420479400409 + (-129009617998644111448256626975203249237920 : Int) * 423187569230689993149342334865848506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P05LogArgument.num = (950345333383442703723549746899420479400409 : Int) ∧ q11EdgeS003G032082P05LogArgument.den = (423187569230689993149342334865848506250000 : Nat) := N3.canonical hInt2 (57447818945829586867292387371978294800489) (-129009617998644111448256626975203249237920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 950345333383442703723549746899420479400409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (950345333383442703723549746899420479400409 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 950345333383442703723549746899420479400409 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 423187569230689993149342334865848506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (423187569230689993149342334865848506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 423187569230689993149342334865848506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (846375138461379986298684669731697012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (950345333383442703723549746899420479400409 : Int) * 1 * (846375138461379986298684669731697012500000 : Int) = (950345333383442703723549746899420479400409 : Int) * 423187569230689993149342334865848506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P05LogArgument / pow2z (1 : Int)) = N3.frac (950345333383442703723549746899420479400409) (846375138461379986298684669731697012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (846375138461379986298684669731697012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 846375138461379986298684669731697012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (950345333383442703723549746899420479400409 : Int) * 3 ≤ (4 : Int) * 846375138461379986298684669731697012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534464553695191834024089438228526611798773 rfl
  have hBridge42 : (q11EdgeS003G032082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (846375138461379986298684669731697012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 846375138461379986298684669731697012499999 rfl
  have hInt45 : (2 : Int) * 846375138461379986298684669731697012500000 ≤ (950345333383442703723549746899420479400409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1158285723227568138573279901234867413201227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 950345333383442703723549746899420479400409 : Int) - (Nat.log2 423187569230689993149342334865848506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G032082P05LogDown_exact : rdn (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK) = q11EdgeS003G032082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogArgument = N3.frac (950345333383442703723549746899420479400409) (423187569230689993149342334865848506250000) := rfl
  have hInt10 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846375138461379986298684669731697012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (950345333383442703723549746899420479400409 : Int) * 1 * (846375138461379986298684669731697012500000 : Int) = (950345333383442703723549746899420479400409 : Int) * 423187569230689993149342334865848506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK) = N3.frac (950345333383442703723549746899420479400409) (846375138461379986298684669731697012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (846375138461379986298684669731697012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1234577549568 : Int) * 846375138461379986298684669731697012500000 ≤ (950345333383442703723549746899420479400409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 827267449563144819408742546137710470160384 rfl
  have hInt18 : (950345333383442703723549746899420479400409 : Int) * 1099511627776 < ((1234577549568 : Int)+1) * 846375138461379986298684669731697012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19107688898235166889942123593986542339615 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK)) = N3.frac (1234577549568) 1099511627776 := root129_rdn_cert (1234577549568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P05LogDown = N3.frac (4822568553) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1234577549568 : Int) * 4294967296 = (4822568553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK)) = q11EdgeS003G032082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P05LogUp_exact : rup (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK) = q11EdgeS003G032082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogArgument = N3.frac (950345333383442703723549746899420479400409) (423187569230689993149342334865848506250000) := rfl
  have hInt10 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846375138461379986298684669731697012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (950345333383442703723549746899420479400409 : Int) * 1 * (846375138461379986298684669731697012500000 : Int) = (950345333383442703723549746899420479400409 : Int) * 423187569230689993149342334865848506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK) = N3.frac (950345333383442703723549746899420479400409) (846375138461379986298684669731697012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (846375138461379986298684669731697012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1234577549569 : Int)-1) * 846375138461379986298684669731697012500000 < (950345333383442703723549746899420479400409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827267449563144819408742546137710470160383 rfl
  have hInt18 : (950345333383442703723549746899420479400409 : Int) * 1099511627776 ≤ (1234577549569 : Int) * 846375138461379986298684669731697012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19107688898235166889942123593986542339616 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK)) = N3.frac (1234577549569) 1099511627776 := root129_rup_cert (1234577549569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P05LogUp = N3.frac (1234577549569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1234577549569 : Int) * 1099511627776 = (1234577549569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P05LogArgument / pow2z q11EdgeS003G032082P05LogK)) = q11EdgeS003G032082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P05LogY_exact : logCoordinate q11EdgeS003G032082P05LogDown = q11EdgeS003G032082P05LogY := by
  have hBridge1 : q11EdgeS003G032082P05LogDown = N3.frac (4822568553) (4294967296) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((4822568553 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (527601257 : Int) * 4294967296 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P05LogDown - (1 : Rat)) = N3.frac (527601257) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((4822568553 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (9117535849 : Int) * 4294967296 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P05LogDown + (1 : Rat)) = N3.frac (9117535849) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527601257 : Int) * 4294967296 * (9117535849 : Int) = (527601257 : Int) * 4294967296 * (9117535849 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P05LogDown - (1 : Rat)) / (q11EdgeS003G032082P05LogDown + (1 : Rat))) = N3.frac (527601257) (9117535849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P05LogDown = ((q11EdgeS003G032082P05LogDown - (1 : Rat)) / (q11EdgeS003G032082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P05LogDown = N3.frac (527601257) (9117535849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt23 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (527601257 : Int) * 9117535849 = (527601257 : Int) * 9117535849 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P05LogDown = q11EdgeS003G032082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P05LogH0 : Rat := ((13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228 : Rat) / 13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465)
def q11EdgeS003G032082P05LogH1 : Rat := ((55268233991106441142380119140295705189386043635316513999266502288165373103528487587 : Rat) / 165471451150361409333949268240384294739977508982774914911782299973035513128315691465)
def q11EdgeS003G032082P05LogH2 : Rat := ((399060123574756836706488376955527490276032078573571159390447968 : Rat) / 1990527199796093430558217923697034354730215345028252015600369465)
def q11EdgeS003G032082P05LogH3 : Rat := ((685926879117528445558771683388140753321935 : Rat) / 4788981429222720564306009979345910272529493)
def q11EdgeS003G032082P05LogH4 : Rat := ((916929327313293479252 : Rat) / 8229816535822214929299)
def q11EdgeS003G032082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P05LogP1 : Rat := ((278363086387980049 : Rat) / 83129459957800150801)
def q11EdgeS003G032082P05LogP2 : Rat := ((77486007863442043642670946422042401 : Rat) / 6910507112875498649792222192418340941601)
def q11EdgeS003G032082P05LogP3 : Rat := ((21569244300751018978193195329723993448909871420057649 : Rat) / 574466724327876891935993628772592887368027516602670134372401)
def q11EdgeS003G032082P05LogP4 : Rat := ((6004081414613402221112775636142084200175221279134180383682480241844801 : Rat) / 47755108557102859836637595451770359232316741409170249613789985562203611292443201)
def q11EdgeS003G032082P05LogP5 : Rat := ((1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249 : Rat) / 3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001)
def q11EdgeS003G032082P05LogP6 : Rat := ((465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201 : Rat) / 330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801)
theorem q11EdgeS003G032082P05LogH6_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 6 0 = q11EdgeS003G032082P05LogH6 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P05LogH5_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 5 1 = q11EdgeS003G032082P05LogH5 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278363086387980049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 83129459957800150801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH6)) = q11EdgeS003G032082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 5 0 q11EdgeS003G032082P05LogH6 q11EdgeS003G032082P05LogH5 q11EdgeS003G032082P05LogH6_exact hBridge32
theorem q11EdgeS003G032082P05LogH4_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 4 2 = q11EdgeS003G032082P05LogH4 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH4 = N3.frac (916929327313293479252) (8229816535822214929299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (914424059535801658811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278363086387980049 : Int) * (1 : Int) * (914424059535801658811 : Int) = (278363086387980049 : Int) * 83129459957800150801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH5) = N3.frac (278363086387980049) (914424059535801658811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (914424059535801658811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8229816535822214929299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 914424059535801658811 + (278363086387980049 : Int) * 9) * (8229816535822214929299 : Int) = (916929327313293479252 : Int) * 9 * 914424059535801658811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH5)) = N3.frac (916929327313293479252) (8229816535822214929299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8229816535822214929299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8229816535822214929299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (916929327313293479252 : Int) * 8229816535822214929299 = (916929327313293479252 : Int) * 8229816535822214929299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH5)) = q11EdgeS003G032082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 4 1 q11EdgeS003G032082P05LogH5 q11EdgeS003G032082P05LogH4 q11EdgeS003G032082P05LogH5_exact hBridge32
theorem q11EdgeS003G032082P05LogH3_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 3 3 = q11EdgeS003G032082P05LogH3 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH3 = N3.frac (685926879117528445558771683388140753321935) (4788981429222720564306009979345910272529493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P05LogH4 = N3.frac (916929327313293479252) (8229816535822214929299) := rfl
  have hInt19 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8229816535822214929299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (684140204174674366329429997049415753218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278363086387980049 : Int) * (916929327313293479252 : Int) * (684140204174674366329429997049415753218499 : Int) = (255239277550582747048812334103571443348 : Int) * 83129459957800150801 * 8229816535822214929299 := rfl
  have hBridge23 : ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH4) = N3.frac (255239277550582747048812334103571443348) (684140204174674366329429997049415753218499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (684140204174674366329429997049415753218499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4788981429222720564306009979345910272529493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 684140204174674366329429997049415753218499 + (255239277550582747048812334103571443348 : Int) * 7) * (4788981429222720564306009979345910272529493 : Int) = (685926879117528445558771683388140753321935 : Int) * 7 * 684140204174674366329429997049415753218499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH4)) = N3.frac (685926879117528445558771683388140753321935) (4788981429222720564306009979345910272529493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4788981429222720564306009979345910272529493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4788981429222720564306009979345910272529493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (685926879117528445558771683388140753321935 : Int) * 4788981429222720564306009979345910272529493 = (685926879117528445558771683388140753321935 : Int) * 4788981429222720564306009979345910272529493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH4)) = q11EdgeS003G032082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 3 2 q11EdgeS003G032082P05LogH4 q11EdgeS003G032082P05LogH3 q11EdgeS003G032082P05LogH4_exact hBridge32
theorem q11EdgeS003G032082P05LogH2_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 2 4 = q11EdgeS003G032082P05LogH2 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH2 = N3.frac (399060123574756836706488376955527490276032078573571159390447968) (1990527199796093430558217923697034354730215345028252015600369465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P05LogH3 = N3.frac (685926879117528445558771683388140753321935) (4788981429222720564306009979345910272529493) := rfl
  have hInt19 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4788981429222720564306009979345910272529493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398105439959218686111643584739406870946043069005650403120073893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278363086387980049 : Int) * (685926879117528445558771683388140753321935 : Int) * (398105439959218686111643584739406870946043069005650403120073893 : Int) = (190936723107630118968958443224123865997801913584151254074815 : Int) * 83129459957800150801 * 4788981429222720564306009979345910272529493 := rfl
  have hBridge23 : ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH3) = N3.frac (190936723107630118968958443224123865997801913584151254074815) (398105439959218686111643584739406870946043069005650403120073893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398105439959218686111643584739406870946043069005650403120073893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1990527199796093430558217923697034354730215345028252015600369465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398105439959218686111643584739406870946043069005650403120073893 + (190936723107630118968958443224123865997801913584151254074815 : Int) * 5) * (1990527199796093430558217923697034354730215345028252015600369465 : Int) = (399060123574756836706488376955527490276032078573571159390447968 : Int) * 5 * 398105439959218686111643584739406870946043069005650403120073893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH3)) = N3.frac (399060123574756836706488376955527490276032078573571159390447968) (1990527199796093430558217923697034354730215345028252015600369465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1990527199796093430558217923697034354730215345028252015600369465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1990527199796093430558217923697034354730215345028252015600369465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399060123574756836706488376955527490276032078573571159390447968 : Int) * 1990527199796093430558217923697034354730215345028252015600369465 = (399060123574756836706488376955527490276032078573571159390447968 : Int) * 1990527199796093430558217923697034354730215345028252015600369465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH3)) = q11EdgeS003G032082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 2 3 q11EdgeS003G032082P05LogH3 q11EdgeS003G032082P05LogH2 q11EdgeS003G032082P05LogH3_exact hBridge32
theorem q11EdgeS003G032082P05LogH1_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 1 5 = q11EdgeS003G032082P05LogH1 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH1 = N3.frac (55268233991106441142380119140295705189386043635316513999266502288165373103528487587) (165471451150361409333949268240384294739977508982774914911782299973035513128315691465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P05LogH2 = N3.frac (399060123574756836706488376955527490276032078573571159390447968) (1990527199796093430558217923697034354730215345028252015600369465) := rfl
  have hInt19 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1990527199796093430558217923697034354730215345028252015600369465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278363086387980049 : Int) * (399060123574756836706488376955527490276032078573571159390447968 : Int) * (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) = (111083607652638031063696393500940276060207307724875695339068963820202060756590432 : Int) * 83129459957800150801 * 1990527199796093430558217923697034354730215345028252015600369465 := rfl
  have hBridge23 : ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH2) = N3.frac (111083607652638031063696393500940276060207307724875695339068963820202060756590432) (165471451150361409333949268240384294739977508982774914911782299973035513128315691465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165471451150361409333949268240384294739977508982774914911782299973035513128315691465 + (111083607652638031063696393500940276060207307724875695339068963820202060756590432 : Int) * 3) * (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) = (55268233991106441142380119140295705189386043635316513999266502288165373103528487587 : Int) * 3 * 165471451150361409333949268240384294739977508982774914911782299973035513128315691465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH2)) = N3.frac (55268233991106441142380119140295705189386043635316513999266502288165373103528487587) (165471451150361409333949268240384294739977508982774914911782299973035513128315691465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55268233991106441142380119140295705189386043635316513999266502288165373103528487587 : Int) * 165471451150361409333949268240384294739977508982774914911782299973035513128315691465 = (55268233991106441142380119140295705189386043635316513999266502288165373103528487587 : Int) * 165471451150361409333949268240384294739977508982774914911782299973035513128315691465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH2)) = q11EdgeS003G032082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 1 4 q11EdgeS003G032082P05LogH2 q11EdgeS003G032082P05LogH1 q11EdgeS003G032082P05LogH2_exact hBridge32
theorem q11EdgeS003G032082P05LogH0_exact : hsum (q11EdgeS003G032082P05LogY ^ 2) 0 6 = q11EdgeS003G032082P05LogH0 := by
  have hBridge1 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt2 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge6 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge8 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P05LogH0 = N3.frac (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228) (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P05LogH1 = N3.frac (55268233991106441142380119140295705189386043635316513999266502288165373103528487587) (165471451150361409333949268240384294739977508982774914911782299973035513128315691465) := rfl
  have hInt19 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165471451150361409333949268240384294739977508982774914911782299973035513128315691465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278363086387980049 : Int) * (55268233991106441142380119140295705189386043635316513999266502288165373103528487587 : Int) * (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) = (15384636192977457642883237947576634049741479125524914913144264545304378057260600870440278168900151763 : Int) * 83129459957800150801 * 165471451150361409333949268240384294739977508982774914911782299973035513128315691465 := rfl
  have hBridge23 : ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH1) = N3.frac (15384636192977457642883237947576634049741479125524914913144264545304378057260600870440278168900151763) (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 + (15384636192977457642883237947576634049741479125524914913144264545304378057260600870440278168900151763 : Int) * 1) * (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) = (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228 : Int) * 1 * 13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH1)) = N3.frac (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228) (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228 : Int) * 13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 = (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228 : Int) * 13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P05LogY ^ 2) * q11EdgeS003G032082P05LogH1)) = q11EdgeS003G032082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 0 5 q11EdgeS003G032082P05LogH1 q11EdgeS003G032082P05LogH0 q11EdgeS003G032082P05LogH1_exact hBridge32
theorem q11EdgeS003G032082P05LogP0_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P05LogP0 := by
  have hBridge1 : q11EdgeS003G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P05LogP1_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P05LogP1 := by
  have hBridge1 : q11EdgeS003G032082P05LogP1 = N3.frac (278363086387980049) (83129459957800150801) := rfl
  have hBridge2 : q11EdgeS003G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt4 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge8 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge10 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (278363086387980049 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 1 * 83129459957800150801 := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogP0 * (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278363086387980049 : Int) * 83129459957800150801 = (278363086387980049 : Int) * 83129459957800150801 := rfl
  have hBridge19 : (q11EdgeS003G032082P05LogP0 * (q11EdgeS003G032082P05LogY ^ 2)) = q11EdgeS003G032082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 0 q11EdgeS003G032082P05LogP0 q11EdgeS003G032082P05LogP1 q11EdgeS003G032082P05LogP0_exact hBridge19
theorem q11EdgeS003G032082P05LogP2_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P05LogP2 := by
  have hBridge1 : q11EdgeS003G032082P05LogP2 = N3.frac (77486007863442043642670946422042401) (6910507112875498649792222192418340941601) := rfl
  have hBridge2 : q11EdgeS003G032082P05LogP1 = N3.frac (278363086387980049) (83129459957800150801) := rfl
  have hBridge3 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt4 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge8 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge10 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge9.trans hBridge8
  have hInt11 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6910507112875498649792222192418340941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278363086387980049 : Int) * (278363086387980049 : Int) * (6910507112875498649792222192418340941601 : Int) = (77486007863442043642670946422042401 : Int) * 83129459957800150801 * 83129459957800150801 := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogP1 * (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (77486007863442043642670946422042401) (6910507112875498649792222192418340941601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6910507112875498649792222192418340941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6910507112875498649792222192418340941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77486007863442043642670946422042401 : Int) * 6910507112875498649792222192418340941601 = (77486007863442043642670946422042401 : Int) * 6910507112875498649792222192418340941601 := rfl
  have hBridge19 : (q11EdgeS003G032082P05LogP1 * (q11EdgeS003G032082P05LogY ^ 2)) = q11EdgeS003G032082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 1 q11EdgeS003G032082P05LogP1 q11EdgeS003G032082P05LogP2 q11EdgeS003G032082P05LogP1_exact hBridge19
theorem q11EdgeS003G032082P05LogP3_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P05LogP3 := by
  have hBridge1 : q11EdgeS003G032082P05LogP3 = N3.frac (21569244300751018978193195329723993448909871420057649) (574466724327876891935993628772592887368027516602670134372401) := rfl
  have hBridge2 : q11EdgeS003G032082P05LogP2 = N3.frac (77486007863442043642670946422042401) (6910507112875498649792222192418340941601) := rfl
  have hBridge3 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt4 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge8 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge10 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge9.trans hBridge8
  have hInt11 : (6910507112875498649792222192418340941601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574466724327876891935993628772592887368027516602670134372401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77486007863442043642670946422042401 : Int) * (278363086387980049 : Int) * (574466724327876891935993628772592887368027516602670134372401 : Int) = (21569244300751018978193195329723993448909871420057649 : Int) * 6910507112875498649792222192418340941601 * 83129459957800150801 := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogP2 * (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (21569244300751018978193195329723993448909871420057649) (574466724327876891935993628772592887368027516602670134372401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574466724327876891935993628772592887368027516602670134372401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574466724327876891935993628772592887368027516602670134372401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21569244300751018978193195329723993448909871420057649 : Int) * 574466724327876891935993628772592887368027516602670134372401 = (21569244300751018978193195329723993448909871420057649 : Int) * 574466724327876891935993628772592887368027516602670134372401 := rfl
  have hBridge19 : (q11EdgeS003G032082P05LogP2 * (q11EdgeS003G032082P05LogY ^ 2)) = q11EdgeS003G032082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 2 q11EdgeS003G032082P05LogP2 q11EdgeS003G032082P05LogP3 q11EdgeS003G032082P05LogP2_exact hBridge19
theorem q11EdgeS003G032082P05LogP4_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P05LogP4 := by
  have hBridge1 : q11EdgeS003G032082P05LogP4 = N3.frac (6004081414613402221112775636142084200175221279134180383682480241844801) (47755108557102859836637595451770359232316741409170249613789985562203611292443201) := rfl
  have hBridge2 : q11EdgeS003G032082P05LogP3 = N3.frac (21569244300751018978193195329723993448909871420057649) (574466724327876891935993628772592887368027516602670134372401) := rfl
  have hBridge3 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt4 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge8 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge10 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge9.trans hBridge8
  have hInt11 : (574466724327876891935993628772592887368027516602670134372401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47755108557102859836637595451770359232316741409170249613789985562203611292443201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21569244300751018978193195329723993448909871420057649 : Int) * (278363086387980049 : Int) * (47755108557102859836637595451770359232316741409170249613789985562203611292443201 : Int) = (6004081414613402221112775636142084200175221279134180383682480241844801 : Int) * 574466724327876891935993628772592887368027516602670134372401 * 83129459957800150801 := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogP3 * (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (6004081414613402221112775636142084200175221279134180383682480241844801) (47755108557102859836637595451770359232316741409170249613789985562203611292443201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47755108557102859836637595451770359232316741409170249613789985562203611292443201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47755108557102859836637595451770359232316741409170249613789985562203611292443201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6004081414613402221112775636142084200175221279134180383682480241844801 : Int) * 47755108557102859836637595451770359232316741409170249613789985562203611292443201 = (6004081414613402221112775636142084200175221279134180383682480241844801 : Int) * 47755108557102859836637595451770359232316741409170249613789985562203611292443201 := rfl
  have hBridge19 : (q11EdgeS003G032082P05LogP3 * (q11EdgeS003G032082P05LogY ^ 2)) = q11EdgeS003G032082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 3 q11EdgeS003G032082P05LogP3 q11EdgeS003G032082P05LogP4 q11EdgeS003G032082P05LogP3_exact hBridge19
theorem q11EdgeS003G032082P05LogP5_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P05LogP5 := by
  have hBridge1 : q11EdgeS003G032082P05LogP5 = N3.frac (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249) (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001) := rfl
  have hBridge2 : q11EdgeS003G032082P05LogP4 = N3.frac (6004081414613402221112775636142084200175221279134180383682480241844801) (47755108557102859836637595451770359232316741409170249613789985562203611292443201) := rfl
  have hBridge3 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt4 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge8 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge10 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge9.trans hBridge8
  have hInt11 : (47755108557102859836637595451770359232316741409170249613789985562203611292443201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6004081414613402221112775636142084200175221279134180383682480241844801 : Int) * (278363086387980049 : Int) * (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 : Int) = (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249 : Int) * 47755108557102859836637595451770359232316741409170249613789985562203611292443201 * 83129459957800150801 := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogP4 * (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249) (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249 : Int) * 3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 = (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249 : Int) * 3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 := rfl
  have hBridge19 : (q11EdgeS003G032082P05LogP4 * (q11EdgeS003G032082P05LogY ^ 2)) = q11EdgeS003G032082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 4 q11EdgeS003G032082P05LogP4 q11EdgeS003G032082P05LogP5 q11EdgeS003G032082P05LogP4_exact hBridge19
theorem q11EdgeS003G032082P05LogP6_exact : (q11EdgeS003G032082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P05LogP6 := by
  have hBridge1 : q11EdgeS003G032082P05LogP6 = N3.frac (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201) (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801) := rfl
  have hBridge2 : q11EdgeS003G032082P05LogP5 = N3.frac (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249) (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001) := rfl
  have hBridge3 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hInt4 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge8 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge10 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge9.trans hBridge8
  have hInt11 : (3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1671314633496495940669903689906167218269028334938766020146841227089912624088363742375249 : Int) * (278363086387980049 : Int) * (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 : Int) = (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201 : Int) * 3969856384578081523083756360166385703709827825122138003589506763774657235209325749127143429527154001 * 83129459957800150801 := rfl
  have hBridge15 : (q11EdgeS003G032082P05LogP5 * (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201) (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201 : Int) * 330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 = (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201 : Int) * 330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 := rfl
  have hBridge19 : (q11EdgeS003G032082P05LogP5 * (q11EdgeS003G032082P05LogY ^ 2)) = q11EdgeS003G032082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05LogY ^ 2) 5 q11EdgeS003G032082P05LogP5 q11EdgeS003G032082P05LogP6 q11EdgeS003G032082P05LogP5_exact hBridge19
def q11EdgeS003G032082P05LogPositive : QI := ⟨((222378953651 : Rat) / 274877906944), ((444757907303 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082P05LogPositive_exact : logPos q11EdgeS003G032082P05LogArgument q11EdgeS003G032082P05LogK = q11EdgeS003G032082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P05LogArgument q11EdgeS003G032082P05LogK q11EdgeS003G032082P05LogDown q11EdgeS003G032082P05LogUp q11EdgeS003G032082P05LogY q11EdgeS003G032082P05LogH0 q11EdgeS003G032082P05LogP6 q11EdgeS003G032082P05LogPositive
    q11EdgeS003G032082P05LogDown_exact q11EdgeS003G032082P05LogUp_exact q11EdgeS003G032082P05LogY_exact q11EdgeS003G032082P05LogH0_exact q11EdgeS003G032082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P05LogDown = N3.frac (4822568553) (4294967296) := rfl
  have hBridge5 : q11EdgeS003G032082P05LogUp = N3.frac (1234577549569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P05LogY = N3.frac (527601257) (9117535849) := rfl
  have hBridge7 : q11EdgeS003G032082P05LogH0 = N3.frac (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228) (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465) := rfl
  have hBridge8 : q11EdgeS003G032082P05LogP6 = N3.frac (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201) (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt11 : (0 : Int) * 4294967296 < (4822568553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4822568552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (9117535849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9117535848 rfl
  have hInt15 : (0 : Int) * 9117535849 ≤ (527601257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527601257 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (527601257 : Int) * (13770937008756029935128099025924103097404294893173733097350785201024491698057574321595992261480488765228 : Int) * (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) = (7265563675887501400103213502098032380788099422837142301544777641997519507681240670444967763319378553508670691596 : Int) * 9117535849 * 13755552372563052477485215787976526463354553414048208182437640936479187320000313720725551983311588613465 := rfl
  have hBridge21 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0) = N3.frac (7265563675887501400103213502098032380788099422837142301544777641997519507681240670444967763319378553508670691596) (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7265563675887501400103213502098032380788099422837142301544777641997519507681240670444967763319378553508670691596 : Int) * (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) = (14531127351775002800206427004196064761576198845674284603089555283995039015362481340889935526638757107017341383192 : Int) * 1 * 125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) = N3.frac (14531127351775002800206427004196064761576198845674284603089555283995039015362481340889935526638757107017341383192) (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3008896398880618581613128750929590023409620742510211314791656128496875221851046548024379269311500957870711352917327915336564111049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527601257 : Int) * (465232299705480313629734834834478083744477868281207838971943749620881323993159295317605226754986483407201 : Int) * (3008896398880618581613128750929590023409620742510211314791656128496875221851046548024379269311500957870711352917327915336564111049 : Int) = (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * 9117535849 * 330012017360000904079047811477334397855639376549953537209465391430990711517963185145287084827507208836279877282150504801 := rfl
  have hBridge31 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) = N3.frac (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657) (3008896398880618581613128750929590023409620742510211314791656128496875221851046548024379269311500957870711352917327915336564111049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (9117535849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (527601257 : Int) * (527601257 : Int) * (83129459957800150801 : Int) = (278363086387980049 : Int) * 9117535849 * 9117535849 := rfl
  have hBridge36 : (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) = N3.frac (278363086387980049) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082P05LogY ^ 2) = (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogY) := pow_two q11EdgeS003G032082P05LogY
  have hBridge38 : (q11EdgeS003G032082P05LogY ^ 2) = N3.frac (278363086387980049) (83129459957800150801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 83129459957800150801 - (278363086387980049 : Int) * 1) * (83129459957800150801 : Int) = (82851096871412170752 : Int) * 1 * 83129459957800150801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2)) = N3.frac (82851096871412170752) (83129459957800150801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3008896398880618581613128750929590023409620742510211314791656128496875221851046548024379269311500957870711352917327915336564111049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (83129459957800150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2998820961260318032873475998493342345343445197996706264572640198956856339899878260051496335134249965892806738392558218760786280448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82851096871412170752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * 83129459957800150801 * (2998820961260318032873475998493342345343445197996706264572640198956856339899878260051496335134249965892806738392558218760786280448 : Int) = (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * 3008896398880618581613128750929590023409620742510211314791656128496875221851046548024379269311500957870711352917327915336564111049 * (82851096871412170752 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))) = N3.frac (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657) (2998820961260318032873475998493342345343445197996706264572640198956856339899878260051496335134249965892806738392558218760786280448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2998820961260318032873475998493342345343445197996706264572640198956856339899878260051496335134249965892806738392558218760786280448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * (1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 : Int) = (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * 1 * 2998820961260318032873475998493342345343445197996706264572640198956856339899878260051496335134249965892806738392558218760786280448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2)))) = N3.frac (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657) (1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G032082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G032082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G032082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1234577549569 : Int) * 4294967296 - (4822568553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge70 : (q11EdgeS003G032082P05LogUp - q11EdgeS003G032082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1234577549568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4822568553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 4294967296 * (1234577549568 : Int) = (1 : Int) * 1099511627776 * (4822568553 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082P05LogUp - q11EdgeS003G032082P05LogDown) / q11EdgeS003G032082P05LogDown) = N3.frac (1) (1234577549568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14531127351775002800206427004196064761576198845674284603089555283995039015362481340889935526638757107017341383192 : Int) * 1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 - (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * 125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785) * (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) = (18241209695041455385850987745276498233056589717394428975164153690968198034875434499777751635010372974376482546327689942126850557839 : Int) * 125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 * 1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) = N3.frac (18241209695041455385850987745276498233056589717394428975164153690968198034875434499777751635010372974376482546327689942126850557839) (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((18241209695041455385850987745276498233056589717394428975164153690968198034875434499777751635010372974376482546327689942126850557839 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520) * (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 : Int) = (12146852984035331011852911272419753767257252736064821200181419609022931173319586397558472953005813598833218403977470723874025275901155204721675359 : Int) * 157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogK : Rat) * L2.lo)) = N3.frac (12146852984035331011852911272419753767257252736064821200181419609022931173319586397558472953005813598833218403977470723874025275901155204721675359) (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14531127351775002800206427004196064761576198845674284603089555283995039015362481340889935526638757107017341383192 : Int) * 1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 + (245457146121612143259802331435358023922537790113845685319851110033270259986615103610802731865700899663648890451657 : Int) * 125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785) * (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) = (18241209695041506931851673283826582791546191142579452708100077598562115203608541486532348824182131242950174343516619308393845405809 : Int) * 125416741879640634976339720314376763200132325549969878317590323445338922232489095039961794498156458920407341606785 * 1499410480630159016436737999246671172671722598998353132286320099478428169949939130025748167567124982946403369196279109380393140224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) = N3.frac (18241209695041506931851673283826582791546191142579452708100077598562115203608541486532348824182131242950174343516619308393845405809) (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1234577549568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18241209695041506931851673283826582791546191142579452708100077598562115203608541486532348824182131242950174343516619308393845405809 : Int) * 1234577549568 + (1 : Int) * 157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520) * (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) = (18241209695169030796611126431425080147733699437221238844726390534442595776696560595108207719038492919195215707947092082825531406449 : Int) * 157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 * 1234577549568 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogUp - q11EdgeS003G032082P05LogDown) / q11EdgeS003G032082P05LogDown)) = N3.frac (18241209695169030796611126431425080147733699437221238844726390534442595776696560595108207719038492919195215707947092082825531406449) (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18241209695169030796611126431425080147733699437221238844726390534442595776696560595108207719038492919195215707947092082825531406449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520) * (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 : Int) = (12146852984047497551132617920923510157962644353815724362440785426700355110231282803520052375181494098241123669710612648151145217839136744112710561 : Int) * 157438100466166696725857489920900473130530872894827078890063610445234957844743608652703557594548123209372353765609306484941279723520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogUp - q11EdgeS003G032082P05LogDown) / q11EdgeS003G032082P05LogDown)) + ((q11EdgeS003G032082P05LogK : Rat) * L2.hi)) = N3.frac (12146852984047497551132617920923510157962644353815724362440785426700355110231282803520052375181494098241123669710612648151145217839136744112710561) (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (889515814604 : Int) * 15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 ≤ (12146852984035331011852911272419753767257252736064821200181419609022931173319586397558472953005813598833218403977470723874025275901155204721675359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070383707068167627568442276782239051161829845084946769280676088618467610321670329615185960191812141912395525436572361131656422343795003919171584 rfl
  have hInt114 : (12146852984035331011852911272419753767257252736064821200181419609022931173319586397558472953005813598833218403977470723874025275901155204721675359 : Int) * 1099511627776 < ((889515814604 : Int)+1) * 15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9944083576768835768070737899084886758558292768328585381947619280075356952203469350551397825298998558444312406616927479122295577656204996080828415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogK : Rat) * L2.lo))) = N3.frac (889515814604) 1099511627776 := root129_rdn_cert (889515814604 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((889515814606 : Int)-1) * 15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 < (12146852984047497551132617920923510157962644353815724362440785426700355110231282803520052375181494098241123669710612648151145217839136744112710561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3433167831062063892063926095962887734283219261612574714010009280130288740141631641736579519187524370204398786148151994298394838019173736656142335 rfl
  have hInt118 : (12146852984047497551132617920923510157962644353815724362440785426700355110231282803520052375181494098241123669710612648151145217839136744112710561 : Int) * 1099511627776 ≤ (889515814606 : Int) * 15014467283837003395639180175867125809720122613413532151228295368693824562525139680166583785490810700356707932053499840253952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11581299452774939503575254079904238075436903351800957437218286088563535822383508038430004266303286330152309145905347845955557161980826263343857664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogUp - q11EdgeS003G032082P05LogDown) / q11EdgeS003G032082P05LogDown)) + ((q11EdgeS003G032082P05LogK : Rat) * L2.hi))) = N3.frac (889515814606) 1099511627776 := root129_rup_cert (889515814606 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082P05LogPositive.lo = N3.frac (222378953651) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G032082P05LogPositive.hi = N3.frac (444757907303) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (889515814604 : Int) * 274877906944 = (222378953651 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogK : Rat) * L2.lo))) = q11EdgeS003G032082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (889515814606 : Int) * 549755813888 = (444757907303 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P05LogY * q11EdgeS003G032082P05LogP6) / ((1 : Rat) - (q11EdgeS003G032082P05LogY ^ 2))))) + ((q11EdgeS003G032082P05LogUp - q11EdgeS003G032082P05LogDown) / q11EdgeS003G032082P05LogDown)) + ((q11EdgeS003G032082P05LogK : Rat) * L2.hi))) = q11EdgeS003G032082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082P05LogValue : QI := ⟨((222378953651 : Rat) / 274877906944), ((444757907303 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082P05LogValue_exact : logI q11EdgeS003G032082P05LogArgument = q11EdgeS003G032082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P05LogArgument q11EdgeS003G032082P05LogK q11EdgeS003G032082P05LogPositive q11EdgeS003G032082P05LogValue q11EdgeS003G032082P05LogK_exact q11EdgeS003G032082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P05LogArgument = N3.frac (950345333383442703723549746899420479400409) (423187569230689993149342334865848506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (423187569230689993149342334865848506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423187569230689993149342334865848506249999 rfl
  have hInt7 : (0 : Int) * 423187569230689993149342334865848506250000 < (950345333383442703723549746899420479400409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 950345333383442703723549746899420479400408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P05LogPositive.lo = N3.frac (222378953651) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G032082P05LogPositive.hi = N3.frac (444757907303) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G032082P05LogValue.lo = N3.frac (222378953651) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G032082P05LogValue.hi = N3.frac (444757907303) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (222378953651 : Int) * 274877906944 = (222378953651 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G032082P05LogPositive.lo = q11EdgeS003G032082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (444757907303 : Int) * 549755813888 = (444757907303 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G032082P05LogPositive.hi = q11EdgeS003G032082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P05AtanMagnitude : Rat := ((930952992750365879653 : Rat) / 289260883412500000000)
def q11EdgeS003G032082P05AtanReduced : Rat := ((289260883412500000000 : Rat) / 930952992750365879653)
def q11EdgeS003G032082P05AtanRatio : Rat := ((226090540899634120347 : Rat) / 4013072854413963518612)
def q11EdgeS003G032082P05AtanDown : Rat := ((61944845675 : Rat) / 1099511627776)
def q11EdgeS003G032082P05AtanUp : Rat := ((15486211419 : Rat) / 274877906944)
def q11EdgeS003G032082P05AtanIndex : Nat := 1
theorem q11EdgeS003G032082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P05AtanArgument = q11EdgeS003G032082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P05AtanArgument = N3.frac (930952992750365879653) (289260883412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt5 : (0 : Int) * 289260883412500000000 ≤ (930952992750365879653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 930952992750365879653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P05AtanMagnitude = N3.frac (930952992750365879653) (289260883412500000000) := rfl
  have hInt8 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (930952992750365879653 : Int) * 289260883412500000000 = (930952992750365879653 : Int) * 289260883412500000000 := rfl
  have hBridge11 : q11EdgeS003G032082P05AtanArgument = q11EdgeS003G032082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P05AtanMagnitude = q11EdgeS003G032082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P05AtanMagnitude = N3.frac (930952992750365879653) (289260883412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt5 : (1 : Int) * 289260883412500000000 < (930952992750365879653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641692109337865879652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 289260883412500000000 * (930952992750365879653 : Int) = (289260883412500000000 : Int) * 1 * (930952992750365879653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P05AtanMagnitude) = N3.frac (289260883412500000000) (930952992750365879653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P05AtanReduced = N3.frac (289260883412500000000) (930952992750365879653) := rfl
  have hInt14 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (289260883412500000000 : Int) * 930952992750365879653 = (289260883412500000000 : Int) * 930952992750365879653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P05AtanMagnitude) = q11EdgeS003G032082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P05AtanIndex_exact : atIdx q11EdgeS003G032082P05AtanReduced = q11EdgeS003G032082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P05AtanReduced = N3.frac (289260883412500000000) (930952992750365879653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (930952992750365879653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930952992750365879652 rfl
  have hInt12 : (1 : Int) * 930952992750365879653 ≤ (289260883412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383134074549634120347 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (930952992750365879653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930952992750365879652 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (289260883412500000000 : Int) * 8 < (3 : Int) * 930952992750365879653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478771910951097638958 rfl
  have hBridge25 : q11EdgeS003G032082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P05AtanIndex]
theorem q11EdgeS003G032082P05AtanRatio_exact : (q11EdgeS003G032082P05AtanReduced - (q11EdgeS003G032082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P05AtanReduced * ((q11EdgeS003G032082P05AtanIndex : Rat) / 4)) = q11EdgeS003G032082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P05AtanReduced = N3.frac (289260883412500000000) (930952992750365879653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3723811971001463518612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((289260883412500000000 : Int) * 4 - (1 : Int) * 930952992750365879653) * (3723811971001463518612 : Int) = (226090540899634120347 : Int) * 930952992750365879653 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P05AtanReduced - ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (226090540899634120347) (3723811971001463518612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (289260883412500000000 : Int) * (1 : Int) * (930952992750365879653 : Int) = (72315220853125000000 : Int) * 930952992750365879653 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P05AtanReduced * ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (72315220853125000000) (930952992750365879653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 930952992750365879653 + (72315220853125000000 : Int) * 1) * (930952992750365879653 : Int) = (1003268213603490879653 : Int) * 1 * 930952992750365879653 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P05AtanReduced * ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1003268213603490879653) (930952992750365879653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3723811971001463518612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (930952992750365879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4013072854413963518612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1003268213603490879653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (226090540899634120347 : Int) * 930952992750365879653 * (4013072854413963518612 : Int) = (226090540899634120347 : Int) * 3723811971001463518612 * (1003268213603490879653 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P05AtanReduced - ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P05AtanReduced * ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (226090540899634120347) (4013072854413963518612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P05AtanRatio = N3.frac (226090540899634120347) (4013072854413963518612) := rfl
  have hInt35 : (4013072854413963518612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4013072854413963518612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (226090540899634120347 : Int) * 4013072854413963518612 = (226090540899634120347 : Int) * 4013072854413963518612 := rfl
  have hBridge38 : ((q11EdgeS003G032082P05AtanReduced - ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P05AtanReduced * ((q11EdgeS003G032082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P05AtanDown_exact : rdn q11EdgeS003G032082P05AtanRatio = q11EdgeS003G032082P05AtanDown := by
  have hBridge1 : q11EdgeS003G032082P05AtanRatio = N3.frac (226090540899634120347) (4013072854413963518612) := rfl
  have hInt2 : 0 < (4013072854413963518612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61944845675 : Int) * 4013072854413963518612 ≤ (226090540899634120347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108302380059521755172 rfl
  have hInt4 : (226090540899634120347 : Int) * 1099511627776 < ((61944845675 : Int)+1) * 4013072854413963518612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3904770474354441763439 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P05AtanRatio) = N3.frac (61944845675) 1099511627776 := root129_rdn_cert (61944845675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61944845675 : Int) * 1099511627776 = (61944845675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P05AtanRatio) = q11EdgeS003G032082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P05AtanUp_exact : rup q11EdgeS003G032082P05AtanRatio = q11EdgeS003G032082P05AtanUp := by
  have hBridge1 : q11EdgeS003G032082P05AtanRatio = N3.frac (226090540899634120347) (4013072854413963518612) := rfl
  have hInt2 : 0 < (4013072854413963518612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61944845676 : Int)-1) * 4013072854413963518612 < (226090540899634120347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108302380059521755171 rfl
  have hInt4 : (226090540899634120347 : Int) * 1099511627776 ≤ (61944845676 : Int) * 4013072854413963518612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3904770474354441763440 rfl
  have hBridge5 : (rup q11EdgeS003G032082P05AtanRatio) = N3.frac (61944845676) 1099511627776 := root129_rup_cert (61944845676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P05AtanUp = N3.frac (15486211419) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61944845676 : Int) * 274877906944 = (15486211419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P05AtanRatio) = q11EdgeS003G032082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P05AtanH0 : Rat := ((1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G032082P05AtanH1 : Rat := ((492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G032082P05AtanH2 : Rat := ((1221655880541399509630015071666319723901818245332694834304387265126785282893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G032082P05AtanH3 : Rat := ((144332398514833857706748537391803250340023410233999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G032082P05AtanH4 : Rat := ((13263649540609624825917311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G032082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P05AtanP1 : Rat := ((3837163905699566205625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G032082P05AtanP2 : Rat := ((14723826839203549412253508807302559781640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G032082P05AtanP3 : Rat := ((56497736901162390426764292764343368845133258969432685568603515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G032082P05AtanP4 : Rat := ((216791076790850784519443209260997366694035209070144311615796333114435172680816650390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G032082P05AtanP5 : Rat := ((831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G032082P05AtanP6 : Rat := ((3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G032082P05AtanH6_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 6 0 = q11EdgeS003G032082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P05AtanH5_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 5 1 = q11EdgeS003G032082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3837163905699566205625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH6)) = q11EdgeS003G032082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P05AtanDown ^ 2) 5 0 q11EdgeS003G032082P05AtanH6 q11EdgeS003G032082P05AtanH5 q11EdgeS003G032082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10a20f87dfa188e0 : q11EdgeS003G032082P05AtanH4 = N3.frac (13263649540609624825917311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanH4_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 4 2 = q11EdgeS003G032082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH4 = N3.frac (13263649540609624825917311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10a20f87dfa188e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3837163905699566205625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3837163905699566205625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH5) = N3.frac (-3837163905699566205625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3837163905699566205625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263649540609624825917311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH5)) = N3.frac (13263649540609624825917311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263649540609624825917311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263649540609624825917311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH5)) = q11EdgeS003G032082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P05AtanDown ^ 2) 4 1 q11EdgeS003G032082P05AtanH5 q11EdgeS003G032082P05AtanH4 q11EdgeS003G032082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65a3413333d57b77 : q11EdgeS003G032082P05AtanH3 = N3.frac (144332398514833857706748537391803250340023410233999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanH3_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 3 3 = q11EdgeS003G032082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH3 = N3.frac (144332398514833857706748537391803250340023410233999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65a3413333d57b77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P05AtanH4 = N3.frac (13263649540609624825917311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10a20f87dfa188e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3837163905699566205625 : Int) * (13263649540609624825917311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-50894797275075885059465863872681229416273074375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH4) = N3.frac (-50894797275075885059465863872681229416273074375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-50894797275075885059465863872681229416273074375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144332398514833857706748537391803250340023410233999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH4)) = N3.frac (144332398514833857706748537391803250340023410233999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144332398514833857706748537391803250340023410233999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144332398514833857706748537391803250340023410233999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH4)) = q11EdgeS003G032082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P05AtanDown ^ 2) 3 2 q11EdgeS003G032082P05AtanH4 q11EdgeS003G032082P05AtanH3 q11EdgeS003G032082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_741f32c4b3306bdf : q11EdgeS003G032082P05AtanH2 = N3.frac (1221655880541399509630015071666319723901818245332694834304387265126785282893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanH2_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 2 4 = q11EdgeS003G032082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH2 = N3.frac (1221655880541399509630015071666319723901818245332694834304387265126785282893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_741f32c4b3306bdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P05AtanH3 = N3.frac (144332398514833857706748537391803250340023410233999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65a3413333d57b77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3837163905699566205625 : Int) * (144332398514833857706748537391803250340023410233999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-553827070004166154242019269704561513325619040421820734777166473800044375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH3) = N3.frac (-553827070004166154242019269704561513325619040421820734777166473800044375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-553827070004166154242019269704561513325619040421820734777166473800044375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221655880541399509630015071666319723901818245332694834304387265126785282893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH3)) = N3.frac (1221655880541399509630015071666319723901818245332694834304387265126785282893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221655880541399509630015071666319723901818245332694834304387265126785282893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221655880541399509630015071666319723901818245332694834304387265126785282893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH3)) = q11EdgeS003G032082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P05AtanDown ^ 2) 2 3 q11EdgeS003G032082P05AtanH3 q11EdgeS003G032082P05AtanH2 q11EdgeS003G032082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb9e632902d7402c : q11EdgeS003G032082P05AtanH1 = N3.frac (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanH1_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 1 5 = q11EdgeS003G032082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH1 = N3.frac (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb9e632902d7402c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P05AtanH2 = N3.frac (1221655880541399509630015071666319723901818245332694834304387265126785282893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_741f32c4b3306bdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3837163905699566205625 : Int) * (1221655880541399509630015071666319723901818245332694834304387265126785282893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-937538769999815845093361772656619108008558494043828788899707857575304804311509928414509646574625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH2) = N3.frac (-937538769999815845093361772656619108008558494043828788899707857575304804311509928414509646574625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-937538769999815845093361772656619108008558494043828788899707857575304804311509928414509646574625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH2)) = N3.frac (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH2)) = q11EdgeS003G032082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P05AtanDown ^ 2) 1 4 q11EdgeS003G032082P05AtanH2 q11EdgeS003G032082P05AtanH1 q11EdgeS003G032082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_735cea2a42b82180 : q11EdgeS003G032082P05AtanH0 = N3.frac (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanH0_exact : hsum (-q11EdgeS003G032082P05AtanDown ^ 2) 0 6 = q11EdgeS003G032082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge8 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (-3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P05AtanH0 = N3.frac (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_735cea2a42b82180
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P05AtanH1 = N3.frac (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb9e632902d7402c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3837163905699566205625 : Int) * (492475466527730413188156652352509919365216186170342961068866903549357451851016457126889732435774431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1889709084602762016538536738889636607217015656330099187651296726728585114219662624346515501929350116632979262703063374375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH1) = N3.frac (-1889709084602762016538536738889636607217015656330099187651296726728585114219662624346515501929350116632979262703063374375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1889709084602762016538536738889636607217015656330099187651296726728585114219662624346515501929350116632979262703063374375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH1)) = N3.frac (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P05AtanDown ^ 2)) * q11EdgeS003G032082P05AtanH1)) = q11EdgeS003G032082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P05AtanDown ^ 2) 0 5 q11EdgeS003G032082P05AtanH1 q11EdgeS003G032082P05AtanH0 q11EdgeS003G032082P05AtanH1_exact hBridge33
theorem q11EdgeS003G032082P05AtanP0_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_418e25f1dee1efc5 : q11EdgeS003G032082P05AtanP1 = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanP1_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP1 = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_418e25f1dee1efc5
  have hBridge2 : q11EdgeS003G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge10 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3837163905699566205625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05AtanP0 * (q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3837163905699566205625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3837163905699566205625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P05AtanP0 * (q11EdgeS003G032082P05AtanDown ^ 2)) = q11EdgeS003G032082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05AtanDown ^ 2) 0 q11EdgeS003G032082P05AtanP0 q11EdgeS003G032082P05AtanP1 q11EdgeS003G032082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9d2b08fc2d68761 : q11EdgeS003G032082P05AtanP2 = N3.frac (14723826839203549412253508807302559781640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanP2_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP2 = N3.frac (14723826839203549412253508807302559781640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9d2b08fc2d68761
  have hBridge2 : q11EdgeS003G032082P05AtanP1 = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_418e25f1dee1efc5
  have hBridge3 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge10 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3837163905699566205625 : Int) * (3837163905699566205625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14723826839203549412253508807302559781640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05AtanP1 * (q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (14723826839203549412253508807302559781640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14723826839203549412253508807302559781640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14723826839203549412253508807302559781640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P05AtanP1 * (q11EdgeS003G032082P05AtanDown ^ 2)) = q11EdgeS003G032082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05AtanDown ^ 2) 1 q11EdgeS003G032082P05AtanP1 q11EdgeS003G032082P05AtanP2 q11EdgeS003G032082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25a28b07b81daad4 : q11EdgeS003G032082P05AtanP3 = N3.frac (56497736901162390426764292764343368845133258969432685568603515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanP3_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP3 = N3.frac (56497736901162390426764292764343368845133258969432685568603515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25a28b07b81daad4
  have hBridge2 : q11EdgeS003G032082P05AtanP2 = N3.frac (14723826839203549412253508807302559781640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9d2b08fc2d68761
  have hBridge3 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge10 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14723826839203549412253508807302559781640625 : Int) * (3837163905699566205625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (56497736901162390426764292764343368845133258969432685568603515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05AtanP2 * (q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (56497736901162390426764292764343368845133258969432685568603515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56497736901162390426764292764343368845133258969432685568603515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (56497736901162390426764292764343368845133258969432685568603515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P05AtanP2 * (q11EdgeS003G032082P05AtanDown ^ 2)) = q11EdgeS003G032082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05AtanDown ^ 2) 2 q11EdgeS003G032082P05AtanP2 q11EdgeS003G032082P05AtanP3 q11EdgeS003G032082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37d3fac0242b1214 : q11EdgeS003G032082P05AtanP4 = N3.frac (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanP4_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP4 = N3.frac (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37d3fac0242b1214
  have hBridge2 : q11EdgeS003G032082P05AtanP3 = N3.frac (56497736901162390426764292764343368845133258969432685568603515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25a28b07b81daad4
  have hBridge3 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge10 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56497736901162390426764292764343368845133258969432685568603515625 : Int) * (3837163905699566205625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05AtanP3 * (q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P05AtanP3 * (q11EdgeS003G032082P05AtanDown ^ 2)) = q11EdgeS003G032082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05AtanDown ^ 2) 3 q11EdgeS003G032082P05AtanP3 q11EdgeS003G032082P05AtanP4 q11EdgeS003G032082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b1d07e816cda493 : q11EdgeS003G032082P05AtanP5 = N3.frac (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanP5_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP5 = N3.frac (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b1d07e816cda493
  have hBridge2 : q11EdgeS003G032082P05AtanP4 = N3.frac (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37d3fac0242b1214
  have hBridge3 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge10 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216791076790850784519443209260997366694035209070144311615796333114435172680816650390625 : Int) * (3837163905699566205625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05AtanP4 * (q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P05AtanP4 * (q11EdgeS003G032082P05AtanDown ^ 2)) = q11EdgeS003G032082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05AtanDown ^ 2) 4 q11EdgeS003G032082P05AtanP4 q11EdgeS003G032082P05AtanP5 q11EdgeS003G032082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e9a5843683f6cc5 : q11EdgeS003G032082P05AtanP6 = N3.frac (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanP6_exact : (q11EdgeS003G032082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P05AtanP6 = N3.frac (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e9a5843683f6cc5
  have hBridge2 : q11EdgeS003G032082P05AtanP5 = N3.frac (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b1d07e816cda493
  have hBridge3 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61944845675 : Int) * (61944845675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3837163905699566205625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P05AtanDown ^ 2) = (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanDown) := pow_two q11EdgeS003G032082P05AtanDown
  have hBridge10 : (q11EdgeS003G032082P05AtanDown ^ 2) = N3.frac (3837163905699566205625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (831862894939595575602873738315482194718789871164349327202560357806307132642925689469270963730716705322265625 : Int) * (3837163905699566205625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P05AtanP5 * (q11EdgeS003G032082P05AtanDown ^ 2)) = N3.frac (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P05AtanP5 * (q11EdgeS003G032082P05AtanDown ^ 2)) = q11EdgeS003G032082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P05AtanDown ^ 2) 5 q11EdgeS003G032082P05AtanP5 q11EdgeS003G032082P05AtanP6 q11EdgeS003G032082P05AtanP5_exact hBridge19
def q11EdgeS003G032082P05AtanSeries : QI := ⟨((1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825 : Rat) / (9009 * 2 ^ 520)), ((1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G032082P05AtanShifted : QI := ⟨((4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G032082P05AtanPositive : QI := ⟨((18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G032082P05AtanValue : QI := ⟨((348968126381 : Rat) / 274877906944), ((697936252763 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7443a4b6265e790d : q11EdgeS003G032082P05AtanSeries.lo = N3.frac (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0cae34ba8facde2 : q11EdgeS003G032082P05AtanSeries.hi = N3.frac (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanSeries_exact : atser q11EdgeS003G032082P05AtanRatio = q11EdgeS003G032082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P05AtanRatio q11EdgeS003G032082P05AtanDown q11EdgeS003G032082P05AtanUp q11EdgeS003G032082P05AtanH0 q11EdgeS003G032082P05AtanP6 q11EdgeS003G032082P05AtanSeries
    q11EdgeS003G032082P05AtanDown_exact q11EdgeS003G032082P05AtanUp_exact q11EdgeS003G032082P05AtanH0_exact q11EdgeS003G032082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P05AtanDown = N3.frac (61944845675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082P05AtanUp = N3.frac (15486211419) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G032082P05AtanH0 = N3.frac (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_735cea2a42b82180
  have hBridge7 : q11EdgeS003G032082P05AtanP6 = N3.frac (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5e9a5843683f6cc5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61944845675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61944845675 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (61944845675 : Int) * (1787609456429624890615013449459197592303269098774321795203995637355940216943451285253997714321206167068447918914410949535193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (110733191905703750347285763964799407064557572121571695256700464899386981783088110066939291590429853398913273498928099802487743366340275 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanH0) = N3.frac (110733191905703750347285763964799407064557572121571695256700464899386981783088110066939291590429853398913273498928099802487743366340275) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61944845675 : Int) * (3191994274952966467014166613333123983204443177063112805214825688161363456017082338705110251272925189575203528876364231109619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) = N3.frac (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) / (13 : Rat)) = N3.frac (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((110733191905703750347285763964799407064557572121571695256700464899386981783088110066939291590429853398913273498928099802487743366340275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanH0) - ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) / (13 : Rat))) = N3.frac (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((110733191905703750347285763964799407064557572121571695256700464899386981783088110066939291590429853398913273498928099802487743366340275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (197727592757445025682642528901657762505240524577481222454148712475181333780562815634856133848961823174056101402961788451175391674041748046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1740286792180910194701336435469955612789873414409228223504933461097796231165395080720807688345288274294631462310979041654221526292342449030820089824401676983575 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanH0) + ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) / (13 : Rat))) = N3.frac (1740286792180910194701336435469955612789873414409228223504933461097796231165395080720807688345288274294631462310979041654221526292342449030820089824401676983575) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15486211419 : Int) * 1099511627776 - (61944845675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G032082P05AtanUp - q11EdgeS003G032082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1740286792180910194701336435469955612789873414409228223504933461097796231165395080720807688345288274294631462310979041654221526292342449030820089824401676983575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanH0) + ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P05AtanUp - q11EdgeS003G032082P05AtanDown)) = N3.frac (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082P05AtanSeries.lo = N3.frac (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7443a4b6265e790d
  have hBridge52 : q11EdgeS003G032082P05AtanSeries.hi = N3.frac (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0cae34ba8facde2
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanH0) - ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) / (13 : Rat))) = q11EdgeS003G032082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanH0) + ((q11EdgeS003G032082P05AtanDown * q11EdgeS003G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P05AtanUp - q11EdgeS003G032082P05AtanDown)) = q11EdgeS003G032082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f3366b9817914eee : q11EdgeS003G032082P05AtanShifted.lo = N3.frac (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_654852774e932c3a : q11EdgeS003G032082P05AtanShifted.hi = N3.frac (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanShifted_exact : atanS q11EdgeS003G032082P05AtanReduced = q11EdgeS003G032082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P05AtanReduced q11EdgeS003G032082P05AtanRatio q11EdgeS003G032082P05AtanIndex q11EdgeS003G032082P05AtanSeries q11EdgeS003G032082P05AtanShifted
    q11EdgeS003G032082P05AtanIndex_exact q11EdgeS003G032082P05AtanRatio_exact q11EdgeS003G032082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P05AtanSeries.lo = N3.frac (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7443a4b6265e790d
  have hBridge9 : q11EdgeS003G032082P05AtanSeries.hi = N3.frac (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0cae34ba8facde2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1740286792180909920650892873651150016647328356711569391241566396708821909715279590119479068485225804384029947649892122412464981787303655701727229602538884014825 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P05AtanSeries.lo) = N3.frac (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1740286792209034027391133209482472422233080049657717344172202186195886376214660054715834956816952111977130461479157922476694278558007539843714797986726045179159 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P05AtanSeries.hi) = N3.frac (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P05AtanShifted.lo = N3.frac (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3366b9817914eee
  have hBridge21 : q11EdgeS003G032082P05AtanShifted.hi = N3.frac (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_654852774e932c3a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P05AtanSeries.lo) = q11EdgeS003G032082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P05AtanSeries.hi) = q11EdgeS003G032082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_221a446e78e81b85 : q11EdgeS003G032082P05AtanPositive.lo = N3.frac (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5c59653dabb5e70 : q11EdgeS003G032082P05AtanPositive.hi = N3.frac (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P05AtanPositive_exact : atanP q11EdgeS003G032082P05AtanMagnitude = q11EdgeS003G032082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P05AtanMagnitude q11EdgeS003G032082P05AtanReduced q11EdgeS003G032082P05AtanShifted q11EdgeS003G032082P05AtanPositive
    q11EdgeS003G032082P05AtanReduced_exact q11EdgeS003G032082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P05AtanMagnitude = N3.frac (930952992750365879653) (289260883412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt7 : (1 : Int) * 289260883412500000000 < (930952992750365879653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641692109337865879652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P05AtanShifted.lo = N3.frac (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3366b9817914eee
  have hBridge24 : q11EdgeS003G032082P05AtanShifted.hi = N3.frac (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_654852774e932c3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4442040854867888057421157476321073182416424171641225541427250672028825151530390280591624179464417693560718648469702115035217965604705897026919121072633309323884214287616129283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P05AtanShifted.hi) = N3.frac (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4442040854854477438256649945178152178832504819469770051112282499904889688134024549399913494272807456931865492555402701282652696496873114666821235762423744920139764948286097149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P05AtanShifted.lo) = N3.frac (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P05AtanPositive.lo = N3.frac (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_221a446e78e81b85
  have hBridge46 : q11EdgeS003G032082P05AtanPositive.hi = N3.frac (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5c59653dabb5e70
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P05AtanShifted.hi) = q11EdgeS003G032082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P05AtanShifted.lo) = q11EdgeS003G032082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P05AtanValue_exact : atanI q11EdgeS003G032082P05AtanArgument = q11EdgeS003G032082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P05AtanArgument q11EdgeS003G032082P05AtanMagnitude q11EdgeS003G032082P05AtanPositive q11EdgeS003G032082P05AtanValue
    q11EdgeS003G032082P05AtanMagnitude_exact q11EdgeS003G032082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P05AtanArgument = N3.frac (930952992750365879653) (289260883412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt7 : (0 : Int) * 289260883412500000000 ≤ (930952992750365879653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 930952992750365879653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P05AtanPositive.lo = N3.frac (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_221a446e78e81b85
  have hBridge10 : q11EdgeS003G032082P05AtanPositive.hi = N3.frac (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5c59653dabb5e70
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1395872505524 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6337420887602561248487283320643596541630704567432481849713109729058354209722752713845946214248778580509239491525660586613267361122991864096617932615455145672957197164899991552 rfl
  have hInt13 : (18719332123592608872551811151544325274513008642290701016460531654643792002654311372016981768235469657925958177528150979375011249855026198380184650905981634819600705444529882877 : Int) * 1099511627776 < ((1395872505524 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8407567105665609804987129668716323839529159528968503494514376238530680476182103818625743916633256695376929577126933753247751770987948888912100419910889046327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P05AtanPositive.lo) = N3.frac (1395872505524) 1099511627776 := root129_rdn_cert (1395872505524 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1395872505526 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6337564682447515637456269106698655715901288003488557052669186226789684016360257502992794265110090614249045856725900746983737521708382516999672741130632742813317128443444330495 rfl
  have hInt17 : (18719332123606019491790043622653587133364300059408956108681299147249732392771814533046637626856604177217169784096860569507007364306121952439587631876745902988388746546491635971 : Int) * 1099511627776 ≤ (1395872505526 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8407423310820655416018143882661264665258576092912428291558299740799350669544599029478895865771944661637123211926693592877281610402558236009045611395711449186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G032082P05AtanPositive.hi) = N3.frac (1395872505526) 1099511627776 := root129_rup_cert (1395872505526 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P05AtanValue.lo = N3.frac (348968126381) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G032082P05AtanValue.hi = N3.frac (697936252763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1395872505524 : Int) * 274877906944 = (348968126381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P05AtanPositive.lo) = q11EdgeS003G032082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1395872505526 : Int) * 549755813888 = (697936252763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P05AtanPositive.hi) = q11EdgeS003G032082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P05 : EV := ⟨⟨((-316317522109 : Rat) / 1099511627776), ((-316317522105 : Rat) / 1099511627776)⟩, ⟨((222378953651 : Rat) / 549755813888), ((444757907303 : Rat) / 1099511627776)⟩, ⟨((348968126381 : Rat) / 274877906944), ((697936252763 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G032082P05AtU_exact : edge q11EdgeS003G032082P05U q11EdgeS003G032082Y = q11EdgeS003G032082P05 := by
  refine q11Edge082_exact q11EdgeS003G032082P05U q11EdgeS003G032082Y q11EdgeS003G032082P05LogArgument q11EdgeS003G032082P05AtanArgument q11EdgeS003G032082P05LogValue q11EdgeS003G032082P05AtanValue q11EdgeS003G032082P05
    q11EdgeS003G032082P05LogArgument_exact q11EdgeS003G032082P05AtanArgument_exact q11EdgeS003G032082P05LogValue_exact q11EdgeS003G032082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P05U = N3.frac (930952992750365879653) (650528684402686422500) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (650528684402686422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650528684402686422499 rfl
  have hInt18 : (0 : Int) * 650528684402686422500 ≤ (930952992750365879653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 930952992750365879653 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P05LogValue.lo = N3.frac (222378953651) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G032082P05LogValue.hi = N3.frac (444757907303) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (222378953651 : Int) * (549755813888 : Int) = (222378953651 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) = N3.frac (222378953651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (444757907303 : Int) * (1099511627776 : Int) = (444757907303 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) = N3.frac (444757907303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P05AtanValue.lo = N3.frac (348968126381) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G032082P05AtanValue.hi = N3.frac (697936252763) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((222378953651 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-327376860237 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) - (1 : Rat)) = N3.frac (-327376860237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (930952992750365879653 : Int) * (-327376860237 : Int) * (357631926351288765335134535680000 : Int) = (-304772467794853404813773743057761 : Int) * 650528684402686422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) - (1 : Rat))) = N3.frac (-304772467794853404813773743057761) (357631926351288765335134535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (348968126381 : Int) * (1117599769847777391672295424 : Int) = (630892678248581290969765625 : Int) * 260211473761074569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.lo) = N3.frac (630892678248581290969765625) (1117599769847777391672295424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-304772467794853404813773743057761 : Int) * 1117599769847777391672295424 + (630892678248581290969765625 : Int) * 357631926351288765335134535680000) * (357631926351288765335134535680000 : Int) = (-102886810755307391703448743057761 : Int) * 357631926351288765335134535680000 * 1117599769847777391672295424 := rfl
  have hBridge57 : ((q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.lo)) = N3.frac (-102886810755307391703448743057761) (357631926351288765335134535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((444757907303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-654753720473 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) - (1 : Rat)) = N3.frac (-654753720473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (930952992750365879653 : Int) * (-654753720473 : Int) * (715263852702577530670269071360000 : Int) = (-609544935588775856634797120235869 : Int) * 650528684402686422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) - (1 : Rat))) = N3.frac (-609544935588775856634797120235869) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (697936252763 : Int) * (2235199539695554783344590848 : Int) = (1261785356498970462460859375 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.hi) = N3.frac (1261785356498970462460859375) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-609544935588775856634797120235869 : Int) * 2235199539695554783344590848 + (1261785356498970462460859375 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (-205773621509105308647322120235869 : Int) * 715263852702577530670269071360000 * 2235199539695554783344590848 := rfl
  have hBridge77 : ((q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.hi)) = N3.frac (-205773621509105308647322120235869) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (357631926351288765335134535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-316317522109 : Int) * 357631926351288765335134535680000 ≤ (-102886810755307391703448743057761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258749446435966332027872649150464 rfl
  have hInt80 : (-102886810755307391703448743057761 : Int) * 1099511627776 < ((-316317522109 : Int)+1) * 357631926351288765335134535680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98882479915322433307261886529535 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.lo))) = N3.frac (-316317522109) 1099511627776 := root129_rdn_cert (-316317522109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-316317522105 : Int)-1) * 715263852702577530670269071360000 < (-205773621509105308647322120235869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31392384751696852932978232262655 rfl
  have hInt84 : (-205773621509105308647322120235869 : Int) * 1099511627776 ≤ (-316317522105 : Int) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683871467950880677737290839097344 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.hi))) = N3.frac (-316317522105) 1099511627776 := root129_rup_cert (-316317522105 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P05.g.lo = N3.frac (-316317522109) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-316317522109 : Int) * 1099511627776 = (-316317522109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.lo))) = q11EdgeS003G032082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P05.g.hi = N3.frac (-316317522105) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-316317522105 : Int) * 1099511627776 = (-316317522105 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P05AtanValue.hi))) = q11EdgeS003G032082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P05.l.lo = N3.frac (222378953651) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (222378953651 : Int) * 549755813888 = (222378953651 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.lo) = q11EdgeS003G032082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P05.l.hi = N3.frac (444757907303) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (444757907303 : Int) * 1099511627776 = (444757907303 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P05LogValue.hi) = q11EdgeS003G032082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P05.a.lo = N3.frac (348968126381) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (348968126381 : Int) * 274877906944 = (348968126381 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G032082P05AtanValue.lo = q11EdgeS003G032082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P05.a.hi = N3.frac (697936252763) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (697936252763 : Int) * 549755813888 = (697936252763 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G032082P05AtanValue.hi = q11EdgeS003G032082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P05_exact : edge (q11EdgeS003G032082X - pinnedEdge 5) q11EdgeS003G032082Y = q11EdgeS003G032082P05 := by
  rw [q11EdgeS003G032082P05U_exact]
  exact q11EdgeS003G032082P05AtU_exact

end Li2Lean.P0.Q11Data
end
