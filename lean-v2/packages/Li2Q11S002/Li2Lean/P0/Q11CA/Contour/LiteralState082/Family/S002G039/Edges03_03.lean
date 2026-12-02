/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G039.Coordinates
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
def q11EdgeS002G039082P03U : Rat := ((554640977715418815039 : Rat) / 315139992627168711250)
def q11EdgeS002G039082P03LogArgument : Rat := ((311952984578658035169814649617806892571521 : Rat) / 99313214953051949685291212370985876562500)
def q11EdgeS002G039082P03AtanArgument : Rat := ((554640977715418815039 : Rat) / 65775150456250000000)
theorem q11EdgeS002G039082P03U_exact : q11EdgeS002G039082X - pinnedEdge 3 = q11EdgeS002G039082P03U := by
  have hBridge1 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260559970508674845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006413892429597038281 : Int) * 32 - (20 : Int) * 1260559970508674845000) * (315139992627168711250 : Int) = (554640977715418815039 : Int) * 1260559970508674845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G039082X - pinnedEdge 3) = N3.frac (554640977715418815039) (315139992627168711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082P03U = N3.frac (554640977715418815039) (315139992627168711250) := rfl
  have hInt9 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (554640977715418815039 : Int) * 315139992627168711250 = (554640977715418815039 : Int) * 315139992627168711250 := rfl
  have hBridge12 : (q11EdgeS002G039082X - pinnedEdge 3) = q11EdgeS002G039082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G039082P03LogArgument_exact : q11EdgeS002G039082P03U ^ 2 + q11EdgeS002G039082Y ^ 2 = q11EdgeS002G039082P03LogArgument := by
  have hBridge1 : q11EdgeS002G039082P03U = N3.frac (554640977715418815039) (315139992627168711250) := rfl
  have hInt2 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554640977715418815039 : Int) * (554640977715418815039 : Int) * (99313214953051949685291212370985876562500 : Int) = (307626614161115710586650587117806892571521 : Int) * 315139992627168711250 * 315139992627168711250 := rfl
  have hBridge6 : (q11EdgeS002G039082P03U * q11EdgeS002G039082P03U) = N3.frac (307626614161115710586650587117806892571521) (99313214953051949685291212370985876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03U ^ 2) = (q11EdgeS002G039082P03U * q11EdgeS002G039082P03U) := pow_two q11EdgeS002G039082P03U
  have hBridge8 : (q11EdgeS002G039082P03U ^ 2) = N3.frac (307626614161115710586650587117806892571521) (99313214953051949685291212370985876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt10 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52620120365000000 : Int) * (52620120365000000 : Int) * (63560457569953247798586375917430961 : Int) = (2768877067227087733225000000000000 : Int) * 252111994101734969 * 252111994101734969 := rfl
  have hBridge14 : (q11EdgeS002G039082Y * q11EdgeS002G039082Y) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G039082Y ^ 2) = (q11EdgeS002G039082Y * q11EdgeS002G039082Y) := pow_two q11EdgeS002G039082Y
  have hBridge16 : (q11EdgeS002G039082Y ^ 2) = N3.frac (2768877067227087733225000000000000) (63560457569953247798586375917430961) := hBridge15.trans hBridge14
  have hInt17 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63560457569953247798586375917430961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((307626614161115710586650587117806892571521 : Int) * 63560457569953247798586375917430961 + (2768877067227087733225000000000000 : Int) * 99313214953051949685291212370985876562500) * (99313214953051949685291212370985876562500 : Int) = (311952984578658035169814649617806892571521 : Int) * 99313214953051949685291212370985876562500 * 63560457569953247798586375917430961 := rfl
  have hBridge21 : ((q11EdgeS002G039082P03U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = N3.frac (311952984578658035169814649617806892571521) (99313214953051949685291212370985876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G039082P03LogArgument = N3.frac (311952984578658035169814649617806892571521) (99313214953051949685291212370985876562500) := rfl
  have hInt23 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311952984578658035169814649617806892571521 : Int) * 99313214953051949685291212370985876562500 = (311952984578658035169814649617806892571521 : Int) * 99313214953051949685291212370985876562500 := rfl
  have hBridge26 : ((q11EdgeS002G039082P03U ^ 2) + (q11EdgeS002G039082Y ^ 2)) = q11EdgeS002G039082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G039082P03AtanArgument_exact : q11EdgeS002G039082P03U / q11EdgeS002G039082Y = q11EdgeS002G039082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G039082P03U = N3.frac (554640977715418815039) (315139992627168711250) := rfl
  have hBridge2 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
  have hInt3 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65775150456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52620120365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (554640977715418815039 : Int) * 252111994101734969 * (65775150456250000000 : Int) = (554640977715418815039 : Int) * 315139992627168711250 * (52620120365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G039082P03U / q11EdgeS002G039082Y) = N3.frac (554640977715418815039) (65775150456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G039082P03AtanArgument = N3.frac (554640977715418815039) (65775150456250000000) := rfl
  have hInt10 : (65775150456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65775150456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (554640977715418815039 : Int) * 65775150456250000000 = (554640977715418815039 : Int) * 65775150456250000000 := rfl
  have hBridge13 : (q11EdgeS002G039082P03U / q11EdgeS002G039082Y) = q11EdgeS002G039082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G039082P03LogK : Int := 2
def q11EdgeS002G039082P03LogDown : Rat := ((863419671857 : Rat) / 1099511627776)
def q11EdgeS002G039082P03LogUp : Rat := ((431709835929 : Rat) / 549755813888)
def q11EdgeS002G039082P03LogY : Rat := ((-236091955919 : Rat) / 1962931299633)
theorem q11EdgeS002G039082P03LogK_exact : logRed q11EdgeS002G039082P03LogArgument = q11EdgeS002G039082P03LogK := by
  have hBridge1 : q11EdgeS002G039082P03LogArgument = N3.frac (311952984578658035169814649617806892571521) (99313214953051949685291212370985876562500) := rfl
  have hInt2 : (99313214953051949685291212370985876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-45487922766206587544257242372578193371619 : Int) * 311952984578658035169814649617806892571521 + (142882226458076836134738657988151271467017 : Int) * 99313214953051949685291212370985876562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G039082P03LogArgument.num = (311952984578658035169814649617806892571521 : Int) ∧ q11EdgeS002G039082P03LogArgument.den = (99313214953051949685291212370985876562500 : Nat) := N3.canonical hInt2 (-45487922766206587544257242372578193371619) (142882226458076836134738657988151271467017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 311952984578658035169814649617806892571521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (311952984578658035169814649617806892571521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 311952984578658035169814649617806892571521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99313214953051949685291212370985876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99313214953051949685291212370985876562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99313214953051949685291212370985876562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198626429906103899370582424741971753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311952984578658035169814649617806892571521 : Int) * 1 * (198626429906103899370582424741971753125000 : Int) = (311952984578658035169814649617806892571521 : Int) * 99313214953051949685291212370985876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G039082P03LogArgument / pow2z (1 : Int)) = N3.frac (311952984578658035169814649617806892571521) (198626429906103899370582424741971753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (198626429906103899370582424741971753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198626429906103899370582424741971753124999 rfl
  have hInt41 : (4 : Int) * 198626429906103899370582424741971753125000 < (311952984578658035169814649617806892571521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141353234111558508027114249885533665214562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G039082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G039082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G039082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 311952984578658035169814649617806892571521 : Int) - (Nat.log2 99313214953051949685291212370985876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G039082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G039082P03LogDown_exact : rdn (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK) = q11EdgeS002G039082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogArgument = N3.frac (311952984578658035169814649617806892571521) (99313214953051949685291212370985876562500) := rfl
  have hInt10 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311952984578658035169814649617806892571521 : Int) * 1 * (397252859812207798741164849483943506250000 : Int) = (311952984578658035169814649617806892571521 : Int) * 99313214953051949685291212370985876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK) = N3.frac (311952984578658035169814649617806892571521) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397252859812207798741164849483943506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863419671857 : Int) * 397252859812207798741164849483943506250000 ≤ (311952984578658035169814649617806892571521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350441527431909962116654769844388603917296 rfl
  have hInt18 : (311952984578658035169814649617806892571521 : Int) * 1099511627776 < ((863419671857 : Int)+1) * 397252859812207798741164849483943506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46811332380297836624510079639554902332703 rfl
  have hBridge19 : (rdn (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK)) = N3.frac (863419671857) 1099511627776 := root129_rdn_cert (863419671857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P03LogDown = N3.frac (863419671857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863419671857 : Int) * 1099511627776 = (863419671857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK)) = q11EdgeS002G039082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P03LogUp_exact : rup (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK) = q11EdgeS002G039082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogArgument = N3.frac (311952984578658035169814649617806892571521) (99313214953051949685291212370985876562500) := rfl
  have hInt10 : (99313214953051949685291212370985876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397252859812207798741164849483943506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311952984578658035169814649617806892571521 : Int) * 1 * (397252859812207798741164849483943506250000 : Int) = (311952984578658035169814649617806892571521 : Int) * 99313214953051949685291212370985876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK) = N3.frac (311952984578658035169814649617806892571521) (397252859812207798741164849483943506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397252859812207798741164849483943506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863419671858 : Int)-1) * 397252859812207798741164849483943506250000 < (311952984578658035169814649617806892571521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350441527431909962116654769844388603917295 rfl
  have hInt18 : (311952984578658035169814649617806892571521 : Int) * 1099511627776 ≤ (863419671858 : Int) * 397252859812207798741164849483943506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46811332380297836624510079639554902332704 rfl
  have hBridge19 : (rup (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK)) = N3.frac (863419671858) 1099511627776 := root129_rup_cert (863419671858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G039082P03LogUp = N3.frac (431709835929) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863419671858 : Int) * 549755813888 = (431709835929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G039082P03LogArgument / pow2z q11EdgeS002G039082P03LogK)) = q11EdgeS002G039082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G039082P03LogY_exact : logCoordinate q11EdgeS002G039082P03LogDown = q11EdgeS002G039082P03LogY := by
  have hBridge1 : q11EdgeS002G039082P03LogDown = N3.frac (863419671857) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((863419671857 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-236091955919 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G039082P03LogDown - (1 : Rat)) = N3.frac (-236091955919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((863419671857 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1962931299633 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G039082P03LogDown + (1 : Rat)) = N3.frac (1962931299633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-236091955919 : Int) * 1099511627776 * (1962931299633 : Int) = (-236091955919 : Int) * 1099511627776 * (1962931299633 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G039082P03LogDown - (1 : Rat)) / (q11EdgeS002G039082P03LogDown + (1 : Rat))) = N3.frac (-236091955919) (1962931299633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G039082P03LogDown = ((q11EdgeS002G039082P03LogDown - (1 : Rat)) / (q11EdgeS002G039082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G039082P03LogDown = N3.frac (-236091955919) (1962931299633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt23 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-236091955919 : Int) * 1962931299633 = (-236091955919 : Int) * 1962931299633 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G039082P03LogDown = q11EdgeS002G039082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G039082P03LogH0 : Rat := ((328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308 : Rat) / 326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865)
def q11EdgeS002G039082P03LogH1 : Rat := ((28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163 : Rat) / 84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785)
def q11EdgeS002G039082P03LogH2 : Rat := ((4450782829206288808787599126918180371818534427848232894601977252993391112288 : Rat) / 22023753106125908539378058961235240046142746755236609344871832920984595036065)
def q11EdgeS002G039082P03LogH3 : Rat := ((165169335731187906466758651347890736705430091306615 : Rat) / 1143170806938769478595492686192231235646853601557517)
def q11EdgeS002G039082P03LogH4 : Rat := ((4765082984746090448610292 : Rat) / 42384092157867882685281579)
def q11EdgeS002G039082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P03LogP1 : Rat := ((55739411649659039134561 : Rat) / 3853099287078898425934689)
def q11EdgeS002G039082P03LogP2 : Rat := ((3106882011050145806429626896383060911864662721 : Rat) / 14846374116087915306434969950548457605803293526721)
def q11EdgeS002G039082P03LogP3 : Rat := ((173175775360844600717797671858019946096208164466858871745405999400481 : Rat) / 57204553522404957245137815483727896223747394169445738558108656937622324769)
def q11EdgeS002G039082P03LogP4 : Rat := ((9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841 : Rat) / 220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841)
def q11EdgeS002G039082P03LogP5 : Rat := ((538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801 : Rat) / 849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449)
def q11EdgeS002G039082P03LogP6 : Rat := ((29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361 : Rat) / 3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361)
theorem q11EdgeS002G039082P03LogH6_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 6 0 = q11EdgeS002G039082P03LogH6 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G039082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G039082P03LogH5_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 5 1 = q11EdgeS002G039082P03LogH5 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55739411649659039134561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3853099287078898425934689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH6)) = q11EdgeS002G039082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 5 0 q11EdgeS002G039082P03LogH6 q11EdgeS002G039082P03LogH5 q11EdgeS002G039082P03LogH6_exact hBridge32
theorem q11EdgeS002G039082P03LogH4_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 4 2 = q11EdgeS002G039082P03LogH4 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH4 = N3.frac (4765082984746090448610292) (42384092157867882685281579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42384092157867882685281579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55739411649659039134561 : Int) * (1 : Int) * (42384092157867882685281579 : Int) = (55739411649659039134561 : Int) * 3853099287078898425934689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH5) = N3.frac (55739411649659039134561) (42384092157867882685281579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42384092157867882685281579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42384092157867882685281579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42384092157867882685281579 + (55739411649659039134561 : Int) * 9) * (42384092157867882685281579 : Int) = (4765082984746090448610292 : Int) * 9 * 42384092157867882685281579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH5)) = N3.frac (4765082984746090448610292) (42384092157867882685281579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42384092157867882685281579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42384092157867882685281579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4765082984746090448610292 : Int) * 42384092157867882685281579 = (4765082984746090448610292 : Int) * 42384092157867882685281579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH5)) = q11EdgeS002G039082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 4 1 q11EdgeS002G039082P03LogH5 q11EdgeS002G039082P03LogH4 q11EdgeS002G039082P03LogH5_exact hBridge32
theorem q11EdgeS002G039082P03LogH3_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 3 3 = q11EdgeS002G039082P03LogH3 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH3 = N3.frac (165169335731187906466758651347890736705430091306615) (1143170806938769478595492686192231235646853601557517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P03LogH4 = N3.frac (4765082984746090448610292) (42384092157867882685281579) := rfl
  have hInt19 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42384092157867882685281579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163310115276967068370784669456033033663836228793931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55739411649659039134561 : Int) * (4765082984746090448610292 : Int) * (163310115276967068370784669456033033663836228793931 : Int) = (265602922031548299424854555979671863084837501812 : Int) * 3853099287078898425934689 * 42384092157867882685281579 := rfl
  have hBridge23 : ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH4) = N3.frac (265602922031548299424854555979671863084837501812) (163310115276967068370784669456033033663836228793931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163310115276967068370784669456033033663836228793931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1143170806938769478595492686192231235646853601557517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163310115276967068370784669456033033663836228793931 + (265602922031548299424854555979671863084837501812 : Int) * 7) * (1143170806938769478595492686192231235646853601557517 : Int) = (165169335731187906466758651347890736705430091306615 : Int) * 7 * 163310115276967068370784669456033033663836228793931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH4)) = N3.frac (165169335731187906466758651347890736705430091306615) (1143170806938769478595492686192231235646853601557517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1143170806938769478595492686192231235646853601557517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1143170806938769478595492686192231235646853601557517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165169335731187906466758651347890736705430091306615 : Int) * 1143170806938769478595492686192231235646853601557517 = (165169335731187906466758651347890736705430091306615 : Int) * 1143170806938769478595492686192231235646853601557517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH4)) = q11EdgeS002G039082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 3 2 q11EdgeS002G039082P03LogH4 q11EdgeS002G039082P03LogH3 q11EdgeS002G039082P03LogH4_exact hBridge32
theorem q11EdgeS002G039082P03LogH2_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 2 4 = q11EdgeS002G039082P03LogH2 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH2 = N3.frac (4450782829206288808787599126918180371818534427848232894601977252993391112288) (22023753106125908539378058961235240046142746755236609344871832920984595036065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P03LogH3 = N3.frac (165169335731187906466758651347890736705430091306615) (1143170806938769478595492686192231235646853601557517) := rfl
  have hInt19 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1143170806938769478595492686192231235646853601557517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4404750621225181707875611792247048009228549351047321868974366584196919007213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55739411649659039134561 : Int) * (165169335731187906466758651347890736705430091306615 : Int) * (4404750621225181707875611792247048009228549351047321868974366584196919007213 : Int) = (9206441596221420182397466934226472517997015360182205125522133759294421015 : Int) * 3853099287078898425934689 * 1143170806938769478595492686192231235646853601557517 := rfl
  have hBridge23 : ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH3) = N3.frac (9206441596221420182397466934226472517997015360182205125522133759294421015) (4404750621225181707875611792247048009228549351047321868974366584196919007213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4404750621225181707875611792247048009228549351047321868974366584196919007213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22023753106125908539378058961235240046142746755236609344871832920984595036065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4404750621225181707875611792247048009228549351047321868974366584196919007213 + (9206441596221420182397466934226472517997015360182205125522133759294421015 : Int) * 5) * (22023753106125908539378058961235240046142746755236609344871832920984595036065 : Int) = (4450782829206288808787599126918180371818534427848232894601977252993391112288 : Int) * 5 * 4404750621225181707875611792247048009228549351047321868974366584196919007213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH3)) = N3.frac (4450782829206288808787599126918180371818534427848232894601977252993391112288) (22023753106125908539378058961235240046142746755236609344871832920984595036065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22023753106125908539378058961235240046142746755236609344871832920984595036065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22023753106125908539378058961235240046142746755236609344871832920984595036065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4450782829206288808787599126918180371818534427848232894601977252993391112288 : Int) * 22023753106125908539378058961235240046142746755236609344871832920984595036065 = (4450782829206288808787599126918180371818534427848232894601977252993391112288 : Int) * 22023753106125908539378058961235240046142746755236609344871832920984595036065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH3)) = q11EdgeS002G039082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 2 3 q11EdgeS002G039082P03LogH3 q11EdgeS002G039082P03LogH2 q11EdgeS002G039082P03LogH3_exact hBridge32
theorem q11EdgeS002G039082P03LogH1_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 1 5 = q11EdgeS002G039082P03LogH1 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH1 = N3.frac (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163) (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P03LogH2 = N3.frac (4450782829206288808787599126918180371818534427848232894601977252993391112288) (22023753106125908539378058961235240046142746755236609344871832920984595036065) := rfl
  have hInt19 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22023753106125908539378058961235240046142746755236609344871832920984595036065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55739411649659039134561 : Int) * (4450782829206288808787599126918180371818534427848232894601977252993391112288 : Int) * (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) = (248084016280363431916472907992767451427098325993011526732510922818244503701650986868206872692585568 : Int) * 3853099287078898425934689 * 22023753106125908539378058961235240046142746755236609344871832920984595036065 := rfl
  have hBridge23 : ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH2) = N3.frac (248084016280363431916472907992767451427098325993011526732510922818244503701650986868206872692585568) (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 + (248084016280363431916472907992767451427098325993011526732510922818244503701650986868206872692585568 : Int) * 3) * (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) = (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163 : Int) * 3 * 84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH2)) = N3.frac (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163) (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163 : Int) * 84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 = (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163 : Int) * 84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH2)) = q11EdgeS002G039082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 1 4 q11EdgeS002G039082P03LogH2 q11EdgeS002G039082P03LogH1 q11EdgeS002G039082P03LogH2_exact hBridge32
theorem q11EdgeS002G039082P03LogH0_exact : hsum (q11EdgeS002G039082P03LogY ^ 2) 0 6 = q11EdgeS002G039082P03LogH0 := by
  have hBridge1 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt2 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge6 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge8 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G039082P03LogH0 = N3.frac (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308) (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G039082P03LogH1 = N3.frac (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163) (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785) := rfl
  have hInt19 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55739411649659039134561 : Int) * (28534653146952167758100593644473488357903031549119457630290625368079874859609495461650045821789105163 : Int) * (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) = (1590504778038205621496640115294742424280800262629304735267273185415318731153670583727907420103879129707246129690282136838443 : Int) * 3853099287078898425934689 * 84859707392015412978552362209442162719427799669379338310674343335784891067723533424345516847289558785 := rfl
  have hBridge23 : ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH1) = N3.frac (1590504778038205621496640115294742424280800262629304735267273185415318731153670583727907420103879129707246129690282136838443) (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 + (1590504778038205621496640115294742424280800262629304735267273185415318731153670583727907420103879129707246129690282136838443 : Int) * 1) * (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) = (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308 : Int) * 1 * 326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH1)) = N3.frac (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308) (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308 : Int) * 326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 = (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308 : Int) * 326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G039082P03LogY ^ 2) * q11EdgeS002G039082P03LogH1)) = q11EdgeS002G039082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 0 5 q11EdgeS002G039082P03LogH1 q11EdgeS002G039082P03LogH0 q11EdgeS002G039082P03LogH1_exact hBridge32
theorem q11EdgeS002G039082P03LogP0_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P03LogP0 := by
  have hBridge1 : q11EdgeS002G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G039082P03LogP1_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P03LogP1 := by
  have hBridge1 : q11EdgeS002G039082P03LogP1 = N3.frac (55739411649659039134561) (3853099287078898425934689) := rfl
  have hBridge2 : q11EdgeS002G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt4 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge8 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge10 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55739411649659039134561 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1 * 3853099287078898425934689 := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogP0 * (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55739411649659039134561 : Int) * 3853099287078898425934689 = (55739411649659039134561 : Int) * 3853099287078898425934689 := rfl
  have hBridge19 : (q11EdgeS002G039082P03LogP0 * (q11EdgeS002G039082P03LogY ^ 2)) = q11EdgeS002G039082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 0 q11EdgeS002G039082P03LogP0 q11EdgeS002G039082P03LogP1 q11EdgeS002G039082P03LogP0_exact hBridge19
theorem q11EdgeS002G039082P03LogP2_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P03LogP2 := by
  have hBridge1 : q11EdgeS002G039082P03LogP2 = N3.frac (3106882011050145806429626896383060911864662721) (14846374116087915306434969950548457605803293526721) := rfl
  have hBridge2 : q11EdgeS002G039082P03LogP1 = N3.frac (55739411649659039134561) (3853099287078898425934689) := rfl
  have hBridge3 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt4 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge8 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge10 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge9.trans hBridge8
  have hInt11 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14846374116087915306434969950548457605803293526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55739411649659039134561 : Int) * (55739411649659039134561 : Int) * (14846374116087915306434969950548457605803293526721 : Int) = (3106882011050145806429626896383060911864662721 : Int) * 3853099287078898425934689 * 3853099287078898425934689 := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogP1 * (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (3106882011050145806429626896383060911864662721) (14846374116087915306434969950548457605803293526721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14846374116087915306434969950548457605803293526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14846374116087915306434969950548457605803293526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3106882011050145806429626896383060911864662721 : Int) * 14846374116087915306434969950548457605803293526721 = (3106882011050145806429626896383060911864662721 : Int) * 14846374116087915306434969950548457605803293526721 := rfl
  have hBridge19 : (q11EdgeS002G039082P03LogP1 * (q11EdgeS002G039082P03LogY ^ 2)) = q11EdgeS002G039082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 1 q11EdgeS002G039082P03LogP1 q11EdgeS002G039082P03LogP2 q11EdgeS002G039082P03LogP1_exact hBridge19
theorem q11EdgeS002G039082P03LogP3_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P03LogP3 := by
  have hBridge1 : q11EdgeS002G039082P03LogP3 = N3.frac (173175775360844600717797671858019946096208164466858871745405999400481) (57204553522404957245137815483727896223747394169445738558108656937622324769) := rfl
  have hBridge2 : q11EdgeS002G039082P03LogP2 = N3.frac (3106882011050145806429626896383060911864662721) (14846374116087915306434969950548457605803293526721) := rfl
  have hBridge3 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt4 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge8 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge10 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge9.trans hBridge8
  have hInt11 : (14846374116087915306434969950548457605803293526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57204553522404957245137815483727896223747394169445738558108656937622324769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3106882011050145806429626896383060911864662721 : Int) * (55739411649659039134561 : Int) * (57204553522404957245137815483727896223747394169445738558108656937622324769 : Int) = (173175775360844600717797671858019946096208164466858871745405999400481 : Int) * 14846374116087915306434969950548457605803293526721 * 3853099287078898425934689 := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogP2 * (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (173175775360844600717797671858019946096208164466858871745405999400481) (57204553522404957245137815483727896223747394169445738558108656937622324769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57204553522404957245137815483727896223747394169445738558108656937622324769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57204553522404957245137815483727896223747394169445738558108656937622324769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173175775360844600717797671858019946096208164466858871745405999400481 : Int) * 57204553522404957245137815483727896223747394169445738558108656937622324769 = (173175775360844600717797671858019946096208164466858871745405999400481 : Int) * 57204553522404957245137815483727896223747394169445738558108656937622324769 := rfl
  have hBridge19 : (q11EdgeS002G039082P03LogP2 * (q11EdgeS002G039082P03LogY ^ 2)) = q11EdgeS002G039082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 2 q11EdgeS002G039082P03LogP2 q11EdgeS002G039082P03LogP3 q11EdgeS002G039082P03LogP2_exact hBridge19
theorem q11EdgeS002G039082P03LogP4_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P03LogP4 := by
  have hBridge1 : q11EdgeS002G039082P03LogP4 = N3.frac (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841) (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841) := rfl
  have hBridge2 : q11EdgeS002G039082P03LogP3 = N3.frac (173175775360844600717797671858019946096208164466858871745405999400481) (57204553522404957245137815483727896223747394169445738558108656937622324769) := rfl
  have hBridge3 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt4 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge8 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge10 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge9.trans hBridge8
  have hInt11 : (57204553522404957245137815483727896223747394169445738558108656937622324769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173175775360844600717797671858019946096208164466858871745405999400481 : Int) * (55739411649659039134561 : Int) * (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 : Int) = (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841 : Int) * 57204553522404957245137815483727896223747394169445738558108656937622324769 * 3853099287078898425934689 := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogP3 * (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841) (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841 : Int) * 220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 = (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841 : Int) * 220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 := rfl
  have hBridge19 : (q11EdgeS002G039082P03LogP3 * (q11EdgeS002G039082P03LogY ^ 2)) = q11EdgeS002G039082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 3 q11EdgeS002G039082P03LogP3 q11EdgeS002G039082P03LogP4 q11EdgeS002G039082P03LogP3_exact hBridge19
theorem q11EdgeS002G039082P03LogP5_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P03LogP5 := by
  have hBridge1 : q11EdgeS002G039082P03LogP5 = N3.frac (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801) (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449) := rfl
  have hBridge2 : q11EdgeS002G039082P03LogP4 = N3.frac (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841) (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841) := rfl
  have hBridge3 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt4 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge8 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge10 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge9.trans hBridge8
  have hInt11 : (220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9652715830586998328849106485531063434560547567355262169358821148018874932975639283087123841 : Int) * (55739411649659039134561 : Int) * (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 : Int) = (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801 : Int) * 220414824394845228515720421323226396673838440699686593014738554118921794981100086816481861941011841 * 3853099287078898425934689 := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogP4 * (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801) (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801 : Int) * 849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 = (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801 : Int) * 849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 := rfl
  have hBridge19 : (q11EdgeS002G039082P03LogP4 * (q11EdgeS002G039082P03LogY ^ 2)) = q11EdgeS002G039082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 4 q11EdgeS002G039082P03LogP4 q11EdgeS002G039082P03LogP5 q11EdgeS002G039082P03LogP4_exact hBridge19
theorem q11EdgeS002G039082P03LogP6_exact : (q11EdgeS002G039082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P03LogP6 := by
  have hBridge1 : q11EdgeS002G039082P03LogP6 = N3.frac (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361) (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361) := rfl
  have hBridge2 : q11EdgeS002G039082P03LogP5 = N3.frac (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801) (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449) := rfl
  have hBridge3 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hInt4 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge8 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge10 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge9.trans hBridge8
  have hInt11 : (849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (538036701218269162646148738474115075573084658586055287810352172194514331612637986304449601498562476389535270168801 : Int) * (55739411649659039134561 : Int) * (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 : Int) = (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361 : Int) * 849280202737398739166698602139312146342415250915330441824882851848656717095550079721266957339618302610281259217032841652449 * 3853099287078898425934689 := rfl
  have hBridge15 : (q11EdgeS002G039082P03LogP5 * (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361) (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361 : Int) * 3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 = (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361 : Int) * 3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 := rfl
  have hBridge19 : (q11EdgeS002G039082P03LogP5 * (q11EdgeS002G039082P03LogY ^ 2)) = q11EdgeS002G039082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03LogY ^ 2) 5 q11EdgeS002G039082P03LogP5 q11EdgeS002G039082P03LogP6 q11EdgeS002G039082P03LogP5_exact hBridge19
def q11EdgeS002G039082P03LogPositive : QI := ⟨((314618062225 : Rat) / 274877906944), ((314618062227 : Rat) / 274877906944)⟩
theorem q11EdgeS002G039082P03LogPositive_exact : logPos q11EdgeS002G039082P03LogArgument q11EdgeS002G039082P03LogK = q11EdgeS002G039082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G039082P03LogArgument q11EdgeS002G039082P03LogK q11EdgeS002G039082P03LogDown q11EdgeS002G039082P03LogUp q11EdgeS002G039082P03LogY q11EdgeS002G039082P03LogH0 q11EdgeS002G039082P03LogP6 q11EdgeS002G039082P03LogPositive
    q11EdgeS002G039082P03LogDown_exact q11EdgeS002G039082P03LogUp_exact q11EdgeS002G039082P03LogY_exact q11EdgeS002G039082P03LogH0_exact q11EdgeS002G039082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03LogDown = N3.frac (863419671857) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P03LogUp = N3.frac (431709835929) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082P03LogY = N3.frac (-236091955919) (1962931299633) := rfl
  have hBridge7 : q11EdgeS002G039082P03LogH0 = N3.frac (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308) (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865) := rfl
  have hBridge8 : q11EdgeS002G039082P03LogP6 = N3.frac (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361) (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (863419671857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863419671856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G039082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1962931299633 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962931299632 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-236091955919 : Int) * 1 < (0 : Int) * 1962931299633 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236091955918 rfl
  have hBridge16 : q11EdgeS002G039082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G039082P03LogY) = N3.frac (236091955919) (1962931299633) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-236091955919) (1962931299633))
  have hInt18 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-236091955919 : Int) * (328563382831936720200675601938929918766110671865031524837847171147148154812940451276415685995856925634665530928247926173031308 : Int) * (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) = (-77571171696155125531015341046984633311358851613034496279562367953331350828658924713523499422453998903570315626220640537946473934942912052 : Int) * 1962931299633 * 326972878053898514579178961823635176341829871602402220102579897961732836081786780692687778575753046504958284798557644036192865 := rfl
  have hBridge22 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0) = N3.frac (-77571171696155125531015341046984633311358851613034496279562367953331350828658924713523499422453998903570315626220640537946473934942912052) (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77571171696155125531015341046984633311358851613034496279562367953331350828658924713523499422453998903570315626220640537946473934942912052 : Int) * (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) = (-155142343392310251062030682093969266622717703226068992559124735906662701657317849427046998844907997807140631252441281075892947869885824104 : Int) * 1 * 641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) = N3.frac (-155142343392310251062030682093969266622717703226068992559124735906662701657317849427046998844907997807140631252441281075892947869885824104) (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6423419720080783648861256097292285234424886798332878726570411964231681976645529169189487570896570768958039921009323340995056884538053593744291493085333397766513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236091955919 : Int) * (29989849171829711897949162101603416341648573092760766802834131604432798297646621902695844880286659389256203642868576976131880931423031361 : Int) * (6423419720080783648861256097292285234424886798332878726570411964231681976645529169189487570896570768958039921009323340995056884538053593744291493085333397766513 : Int) = (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * 1962931299633 * 3272360943697693401291379670580535128013875569824563427510696243993922506707850004302885446105897709043054324024546492234376947979824833224110903361 := rfl
  have hBridge32 : ((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) = N3.frac (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759) (6423419720080783648861256097292285234424886798332878726570411964231681976645529169189487570896570768958039921009323340995056884538053593744291493085333397766513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1962931299633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-236091955919 : Int) * (-236091955919 : Int) * (3853099287078898425934689 : Int) = (55739411649659039134561 : Int) * 1962931299633 * 1962931299633 := rfl
  have hBridge37 : (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) = N3.frac (55739411649659039134561) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G039082P03LogY ^ 2) = (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogY) := pow_two q11EdgeS002G039082P03LogY
  have hBridge39 : (q11EdgeS002G039082P03LogY ^ 2) = N3.frac (55739411649659039134561) (3853099287078898425934689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3853099287078898425934689 - (55739411649659039134561 : Int) * 1) * (3853099287078898425934689 : Int) = (3797359875429239386800128 : Int) * 1 * 3853099287078898425934689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2)) = N3.frac (3797359875429239386800128) (3853099287078898425934689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6423419720080783648861256097292285234424886798332878726570411964231681976645529169189487570896570768958039921009323340995056884538053593744291493085333397766513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3853099287078898425934689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6330497734608783264895245139254393905653031407890632869167063197023440562831285276893115862515407950280972444160142160573697432122227687634602748842424743755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3797359875429239386800128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * 3853099287078898425934689 * (6330497734608783264895245139254393905653031407890632869167063197023440562831285276893115862515407950280972444160142160573697432122227687634602748842424743755776 : Int) = (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * 6423419720080783648861256097292285234424886798332878726570411964231681976645529169189487570896570768958039921009323340995056884538053593744291493085333397766513 * (3797359875429239386800128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))) = N3.frac (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759) (6330497734608783264895245139254393905653031407890632869167063197023440562831285276893115862515407950280972444160142160573697432122227687634602748842424743755776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6330497734608783264895245139254393905653031407890632869167063197023440562831285276893115862515407950280972444160142160573697432122227687634602748842424743755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * (3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 : Int) = (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * 1 * 6330497734608783264895245139254393905653031407890632869167063197023440562831285276893115862515407950280972444160142160573697432122227687634602748842424743755776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2)))) = N3.frac (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759) (3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G039082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G039082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G039082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G039082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((431709835929 : Int) * 1099511627776 - (863419671857 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G039082P03LogUp - q11EdgeS002G039082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863419671857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (863419671857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (863419671857 : Int) = (1 : Int) * 1099511627776 * (863419671857 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G039082P03LogUp - q11EdgeS002G039082P03LogDown) / q11EdgeS002G039082P03LogDown) = N3.frac (1) (863419671857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1218620813912190778492334689306470826838208546018946827314659665427012308345022415801924803534216030429087195500827365910436755683528829869661029152166763172986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155142343392310251062030682093969266622717703226068992559124735906662701657317849427046998844907997807140631252441281075892947869885824104 : Int) * 3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 - (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * 641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545) * (1218620813912190778492334689306470826838208546018946827314659665427012308345022415801924803534216030429087195500827365910436755683528829869661029152166763172986880 : Int) = (-294565654891737707066537630626071350617687983377169399314567940544059576254228726087651296432079603388504873879533863588207442652948384230941601258949170538009871 : Int) * 641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 * 3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) = N3.frac (-294565654891737707066537630626071350617687983377169399314567940544059576254228726087651296432079603388504873879533863588207442652948384230941601258949170538009871) (1218620813912190778492334689306470826838208546018946827314659665427012308345022415801924803534216030429087195500827365910436755683528829869661029152166763172986880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G039082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1218620813912190778492334689306470826838208546018946827314659665427012308345022415801924803534216030429087195500827365910436755683528829869661029152166763172986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (116216737166613653039201229982993204768963675119299586039987532179547530016424409465973358491345980685147018003542648879092860763886340128866293826309849088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-294565654891737707066537630626071350617687983377169399314567940544059576254228726087651296432079603388504873879533863588207442652948384230941601258949170538009871 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1218620813912190778492334689306470826838208546018946827314659665427012308345022415801924803534216030429087195500827365910436755683528829869661029152166763172986880) * (116216737166613653039201229982993204768963675119299586039987532179547530016424409465973358491345980685147018003542648879092860763886340128866293826309849088000000000000000000000 : Int) = (133018637445265190297843107209614790045311536123381239388346140717244122086545275865971938273194444200057425098586456587815703988672900357858217860232333042830552659965495914017 : Int) * 1218620813912190778492334689306470826838208546018946827314659665427012308345022415801924803534216030429087195500827365910436755683528829869661029152166763172986880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogK : Rat) * L2.lo)) = N3.frac (133018637445265190297843107209614790045311536123381239388346140717244122086545275865971938273194444200057425098586456587815703988672900357858217860232333042830552659965495914017) (116216737166613653039201229982993204768963675119299586039987532179547530016424409465973358491345980685147018003542648879092860763886340128866293826309849088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155142343392310251062030682093969266622717703226068992559124735906662701657317849427046998844907997807140631252441281075892947869885824104 : Int) * 3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 + (7080362148693078997985083405394739170152299162405324454027354363022392960685804499690527316741099820612043092649415294159186347992082982022566575759 : Int) * 641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545) * (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 : Int) = (-98188551628761942737347986599207612131844678072050709653171946904819504464900494502641075655772632451538075672554196802289130958815270247662565787597264758225147 : Int) * 641825296463081435045195957614559888433123244525884910150761677682244763630752680905896773179598661317636854358083303811830652183891718545 * 3165248867304391632447622569627196952826515703945316434583531598511720281415642638446557931257703975140486222080071080286848716061113843817301374421212371877888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) = N3.frac (-98188551628761942737347986599207612131844678072050709653171946904819504464900494502641075655772632451538075672554196802289130958815270247662565787597264758225147) (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863419671857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-98188551628761942737347986599207612131844678072050709653171946904819504464900494502641075655772632451538075672554196802289130958815270247662565787597264758225147 : Int) * 863419671857 + (1 : Int) * 406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960) * (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 : Int) = (-98188551628291479819706695636450685852187558175431416124702428105535038146370730775338874826442686801300924750354366520480528016843567670336457472434638760687867 : Int) * 406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 * 863419671857 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogUp - q11EdgeS002G039082P03LogDown) / q11EdgeS002G039082P03LogDown)) = N3.frac (-98188551628291479819706695636450685852187558175431416124702428105535038146370730775338874826442686801300924750354366520480528016843567670336457472434638760687867) (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G039082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (38738912388871217679733743327664401589654558373099862013329177393182510005474803155324452830448660228382339334514216293030953587962113376288764608769949696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-98188551628291479819706695636450685852187558175431416124702428105535038146370730775338874826442686801300924750354366520480528016843567670336457472434638760687867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960) * (38738912388871217679733743327664401589654558373099862013329177393182510005474803155324452830448660228382339334514216293030953587962113376288764608769949696000000000000000000000 : Int) = (44339545815306574167485749727847864007429627458273384009134976126567270949044508773703975932978724258149467946284393282504985467582896156570704424003667845499562833088688276981 : Int) * 406206937970730259497444896435490275612736182006315609104886555142337436115007471933974934511405343476362398500275788636812251894509609956553676384055587724328960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogUp - q11EdgeS002G039082P03LogDown) / q11EdgeS002G039082P03LogDown)) + ((q11EdgeS002G039082P03LogK : Rat) * L2.hi)) = N3.frac (44339545815306574167485749727847864007429627458273384009134976126567270949044508773703975932978724258149467946284393282504985467582896156570704424003667845499562833088688276981) (38738912388871217679733743327664401589654558373099862013329177393182510005474803155324452830448660228382339334514216293030953587962113376288764608769949696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (116216737166613653039201229982993204768963675119299586039987532179547530016424409465973358491345980685147018003542648879092860763886340128866293826309849088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1258472248900 : Int) * 116216737166613653039201229982993204768963675119299586039987532179547530016424409465973358491345980685147018003542648879092860763886340128866293826309849088000000000000000000000 ≤ (133018637445265190297843107209614790045311536123381239388346140717244122086545275865971938273194444200057425098586456587815703988672900357858217860232333042830552659965495914017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100617550683985313561671881629046730256005456318636834588338143935589298219833371007730428951811088774886657602146703418502172523061433518146391473798078504349040415908604936192 rfl
  have hInt115 : (133018637445265190297843107209614790045311536123381239388346140717244122086545275865971938273194444200057425098586456587815703988672900357858217860232333042830552659965495914017 : Int) * 1099511627776 < ((1258472248900 : Int)+1) * 116216737166613653039201229982993204768963675119299586039987532179547530016424409465973358491345980685147018003542648879092860763886340128866293826309849088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15599186482628339477529348353946474512958218800662751451649388243958231796591038458242929539534891910260360401395945460590688240824906610719902352511770583650959584091395063807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogK : Rat) * L2.lo))) = N3.frac (1258472248900) 1099511627776 := root129_rdn_cert (1258472248900 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38738912388871217679733743327664401589654558373099862013329177393182510005474803155324452830448660228382339334514216293030953587962113376288764608769949696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1258472248908 : Int)-1) * 38738912388871217679733743327664401589654558373099862013329177393182510005474803155324452830448660228382339334514216293030953587962113376288764608769949696000000000000000000000 < (44339545815306574167485749727847864007429627458273384009134976126567270949044508773703975932978724258149467946284393282504985467582896156570704424003667845499562833088688276981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255386748266294010428695794674383356543449494175770538142343861059784445268418048598386036328722179777446418331321091873169556801052635768710873274224233733841196028061024255 rfl
  have hInt119 : (44339545815306574167485749727847864007429627458273384009134976126567270949044508773703975932978724258149467946284393282504985467582896156570704424003667845499562833088688276981 : Int) * 1099511627776 ≤ (1258472248908 : Int) * 38738912388871217679733743327664401589654558373099862013329177393182510005474803155324452830448660228382339334514216293030953587962113376288764608769949696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36483525640604923669305047532990018233111108878924091475186833532122725560206385106726066794119938048604892916182895201157784031161060740520053735495725462266158803971938975744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogUp - q11EdgeS002G039082P03LogDown) / q11EdgeS002G039082P03LogDown)) + ((q11EdgeS002G039082P03LogK : Rat) * L2.hi))) = N3.frac (1258472248908) 1099511627776 := root129_rup_cert (1258472248908 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G039082P03LogPositive.lo = N3.frac (314618062225) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G039082P03LogPositive.hi = N3.frac (314618062227) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1258472248900 : Int) * 274877906944 = (314618062225 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogK : Rat) * L2.lo))) = q11EdgeS002G039082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1258472248908 : Int) * 274877906944 = (314618062227 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G039082P03LogY * q11EdgeS002G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G039082P03LogY) * q11EdgeS002G039082P03LogP6) / ((1 : Rat) - (q11EdgeS002G039082P03LogY ^ 2))))) + ((q11EdgeS002G039082P03LogUp - q11EdgeS002G039082P03LogDown) / q11EdgeS002G039082P03LogDown)) + ((q11EdgeS002G039082P03LogK : Rat) * L2.hi))) = q11EdgeS002G039082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G039082P03LogValue : QI := ⟨((314618062225 : Rat) / 274877906944), ((314618062227 : Rat) / 274877906944)⟩
theorem q11EdgeS002G039082P03LogValue_exact : logI q11EdgeS002G039082P03LogArgument = q11EdgeS002G039082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G039082P03LogArgument q11EdgeS002G039082P03LogK q11EdgeS002G039082P03LogPositive q11EdgeS002G039082P03LogValue q11EdgeS002G039082P03LogK_exact q11EdgeS002G039082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03LogArgument = N3.frac (311952984578658035169814649617806892571521) (99313214953051949685291212370985876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99313214953051949685291212370985876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99313214953051949685291212370985876562499 rfl
  have hInt7 : (0 : Int) * 99313214953051949685291212370985876562500 < (311952984578658035169814649617806892571521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311952984578658035169814649617806892571520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G039082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P03LogPositive.lo = N3.frac (314618062225) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G039082P03LogPositive.hi = N3.frac (314618062227) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G039082P03LogValue.lo = N3.frac (314618062225) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G039082P03LogValue.hi = N3.frac (314618062227) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314618062225 : Int) * 274877906944 = (314618062225 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G039082P03LogPositive.lo = q11EdgeS002G039082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314618062227 : Int) * 274877906944 = (314618062227 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G039082P03LogPositive.hi = q11EdgeS002G039082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G039082P03AtanMagnitude : Rat := ((554640977715418815039 : Rat) / 65775150456250000000)
def q11EdgeS002G039082P03AtanReduced : Rat := ((65775150456250000000 : Rat) / 554640977715418815039)
def q11EdgeS002G039082P03AtanRatio : Rat := ((65775150456250000000 : Rat) / 554640977715418815039)
def q11EdgeS002G039082P03AtanDown : Rat := ((130391632877 : Rat) / 1099511627776)
def q11EdgeS002G039082P03AtanUp : Rat := ((65195816439 : Rat) / 549755813888)
def q11EdgeS002G039082P03AtanIndex : Nat := 0
theorem q11EdgeS002G039082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G039082P03AtanArgument = q11EdgeS002G039082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G039082P03AtanArgument = N3.frac (554640977715418815039) (65775150456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65775150456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65775150456249999999 rfl
  have hInt5 : (0 : Int) * 65775150456250000000 ≤ (554640977715418815039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554640977715418815039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G039082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G039082P03AtanMagnitude = N3.frac (554640977715418815039) (65775150456250000000) := rfl
  have hInt8 : (65775150456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65775150456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (554640977715418815039 : Int) * 65775150456250000000 = (554640977715418815039 : Int) * 65775150456250000000 := rfl
  have hBridge11 : q11EdgeS002G039082P03AtanArgument = q11EdgeS002G039082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G039082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G039082P03AtanMagnitude = q11EdgeS002G039082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G039082P03AtanMagnitude = N3.frac (554640977715418815039) (65775150456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65775150456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65775150456249999999 rfl
  have hInt5 : (1 : Int) * 65775150456250000000 < (554640977715418815039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488865827259168815038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65775150456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65775150456250000000 * (554640977715418815039 : Int) = (65775150456250000000 : Int) * 1 * (554640977715418815039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G039082P03AtanMagnitude) = N3.frac (65775150456250000000) (554640977715418815039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G039082P03AtanReduced = N3.frac (65775150456250000000) (554640977715418815039) := rfl
  have hInt14 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65775150456250000000 : Int) * 554640977715418815039 = (65775150456250000000 : Int) * 554640977715418815039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G039082P03AtanMagnitude) = q11EdgeS002G039082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G039082P03AtanIndex_exact : atIdx q11EdgeS002G039082P03AtanReduced = q11EdgeS002G039082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G039082P03AtanReduced = N3.frac (65775150456250000000) (554640977715418815039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (554640977715418815039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554640977715418815038 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65775150456250000000 : Int) * 8 < (1 : Int) * 554640977715418815039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28439774065418815038 rfl
  have hBridge13 : q11EdgeS002G039082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G039082P03AtanIndex]
theorem q11EdgeS002G039082P03AtanRatio_exact : (q11EdgeS002G039082P03AtanReduced - (q11EdgeS002G039082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G039082P03AtanReduced * ((q11EdgeS002G039082P03AtanIndex : Rat) / 4)) = q11EdgeS002G039082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G039082P03AtanReduced = N3.frac (65775150456250000000) (554640977715418815039) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G039082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G039082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G039082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65775150456250000000 : Int) * 1 - (0 : Int) * 554640977715418815039) * (554640977715418815039 : Int) = (65775150456250000000 : Int) * 554640977715418815039 * 1 := rfl
  have hBridge16 : (q11EdgeS002G039082P03AtanReduced - ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (65775150456250000000) (554640977715418815039) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65775150456250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 554640977715418815039 * 1 := rfl
  have hBridge22 : (q11EdgeS002G039082P03AtanReduced * ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G039082P03AtanReduced * ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65775150456250000000 : Int) * 1 * (554640977715418815039 : Int) = (65775150456250000000 : Int) * 554640977715418815039 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P03AtanReduced - ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P03AtanReduced * ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65775150456250000000) (554640977715418815039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G039082P03AtanRatio = N3.frac (65775150456250000000) (554640977715418815039) := rfl
  have hInt35 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (554640977715418815039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65775150456250000000 : Int) * 554640977715418815039 = (65775150456250000000 : Int) * 554640977715418815039 := rfl
  have hBridge38 : ((q11EdgeS002G039082P03AtanReduced - ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G039082P03AtanReduced * ((q11EdgeS002G039082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G039082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G039082P03AtanDown_exact : rdn q11EdgeS002G039082P03AtanRatio = q11EdgeS002G039082P03AtanDown := by
  have hBridge1 : q11EdgeS002G039082P03AtanRatio = N3.frac (65775150456250000000) (554640977715418815039) := rfl
  have hInt2 : 0 < (554640977715418815039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130391632877 : Int) * 554640977715418815039 ≤ (65775150456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553518259936345562797 rfl
  have hInt4 : (65775150456250000000 : Int) * 1099511627776 < ((130391632877 : Int)+1) * 554640977715418815039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122717779073252241 rfl
  have hBridge5 : (rdn q11EdgeS002G039082P03AtanRatio) = N3.frac (130391632877) 1099511627776 := root129_rdn_cert (130391632877 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130391632877 : Int) * 1099511627776 = (130391632877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G039082P03AtanRatio) = q11EdgeS002G039082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G039082P03AtanUp_exact : rup q11EdgeS002G039082P03AtanRatio = q11EdgeS002G039082P03AtanUp := by
  have hBridge1 : q11EdgeS002G039082P03AtanRatio = N3.frac (65775150456250000000) (554640977715418815039) := rfl
  have hInt2 : 0 < (554640977715418815039 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130391632878 : Int)-1) * 554640977715418815039 < (65775150456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553518259936345562796 rfl
  have hInt4 : (65775150456250000000 : Int) * 1099511627776 ≤ (130391632878 : Int) * 554640977715418815039 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1122717779073252242 rfl
  have hBridge5 : (rup q11EdgeS002G039082P03AtanRatio) = N3.frac (130391632878) 1099511627776 := root129_rup_cert (130391632878 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G039082P03AtanUp = N3.frac (65195816439) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130391632878 : Int) * 549755813888 = (65195816439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G039082P03AtanRatio) = q11EdgeS002G039082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G039082P03AtanH0 : Rat := ((809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G039082P03AtanH1 : Rat := ((222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G039082P03AtanH2 : Rat := ((110205276635944166212735006803288999594351867601117518537599974041441838583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G039082P03AtanH3 : Rat := ((13011291392293838462399891300291693942451728713709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G039082P03AtanH4 : Rat := ((1195015110403813436008525 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G039082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G039082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G039082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G039082P03AtanP1 : Rat := ((17001977924330347297129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G039082P03AtanP2 : Rat := ((289067253339416464682189782497112435811642641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G039082P03AtanP3 : Rat := ((4914715059923566597397896486340109310048356689876646935803993277689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G039082P03AtanP4 : Rat := ((83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G039082P03AtanP5 : Rat := ((1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G039082P03AtanP6 : Rat := ((24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G039082P03AtanH6_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 6 0 = q11EdgeS002G039082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G039082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G039082P03AtanH5_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 5 1 = q11EdgeS002G039082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17001977924330347297129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH6)) = q11EdgeS002G039082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P03AtanDown ^ 2) 5 0 q11EdgeS002G039082P03AtanH6 q11EdgeS002G039082P03AtanH5 q11EdgeS002G039082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e861458b8451f60c : q11EdgeS002G039082P03AtanH4 = N3.frac (1195015110403813436008525) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanH4_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 4 2 = q11EdgeS002G039082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH4 = N3.frac (1195015110403813436008525) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e861458b8451f60c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17001977924330347297129 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1545634356757304299739 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH5) = N3.frac (-1545634356757304299739) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1545634356757304299739 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1195015110403813436008525 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH5)) = N3.frac (1195015110403813436008525) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1195015110403813436008525 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1195015110403813436008525 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH5)) = q11EdgeS002G039082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P03AtanDown ^ 2) 4 1 q11EdgeS002G039082P03AtanH5 q11EdgeS002G039082P03AtanH4 q11EdgeS002G039082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80857d22a39fbb7a : q11EdgeS002G039082P03AtanH3 = N3.frac (13011291392293838462399891300291693942451728713709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanH3_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 3 3 = q11EdgeS002G039082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH3 = N3.frac (13011291392293838462399891300291693942451728713709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80857d22a39fbb7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P03AtanH4 = N3.frac (1195015110403813436008525) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e861458b8451f60c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-17001977924330347297129 : Int) * (1195015110403813436008525 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-20317620526326828776181742022121890635952024725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH4) = N3.frac (-20317620526326828776181742022121890635952024725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-20317620526326828776181742022121890635952024725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13011291392293838462399891300291693942451728713709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH4)) = N3.frac (13011291392293838462399891300291693942451728713709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13011291392293838462399891300291693942451728713709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13011291392293838462399891300291693942451728713709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH4)) = q11EdgeS002G039082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P03AtanDown ^ 2) 3 2 q11EdgeS002G039082P03AtanH4 q11EdgeS002G039082P03AtanH3 q11EdgeS002G039082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aadb0d77158c464c : q11EdgeS002G039082P03AtanH2 = N3.frac (110205276635944166212735006803288999594351867601117518537599974041441838583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanH2_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 2 4 = q11EdgeS002G039082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH2 = N3.frac (110205276635944166212735006803288999594351867601117518537599974041441838583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aadb0d77158c464c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P03AtanH3 = N3.frac (13011291392293838462399891300291693942451728713709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80857d22a39fbb7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-17001977924330347297129 : Int) * (13011291392293838462399891300291693942451728713709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-221217689018809310202547148702973380555923580409295164812243327998641461 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH3) = N3.frac (-221217689018809310202547148702973380555923580409295164812243327998641461) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-221217689018809310202547148702973380555923580409295164812243327998641461 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110205276635944166212735006803288999594351867601117518537599974041441838583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH3)) = N3.frac (110205276635944166212735006803288999594351867601117518537599974041441838583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110205276635944166212735006803288999594351867601117518537599974041441838583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110205276635944166212735006803288999594351867601117518537599974041441838583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH3)) = q11EdgeS002G039082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P03AtanDown ^ 2) 2 3 q11EdgeS002G039082P03AtanH3 q11EdgeS002G039082P03AtanH2 q11EdgeS002G039082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_722343e429bee129 : q11EdgeS002G039082P03AtanH1 = N3.frac (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanH1_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 1 5 = q11EdgeS002G039082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH1 = N3.frac (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_722343e429bee129
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P03AtanH2 = N3.frac (110205276635944166212735006803288999594351867601117518537599974041441838583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aadb0d77158c464c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-17001977924330347297129 : Int) * (110205276635944166212735006803288999594351867601117518537599974041441838583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1873707680509041714111545162368841915611401355645823404782537959944354904901348315701950357328207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH2) = N3.frac (-1873707680509041714111545162368841915611401355645823404782537959944354904901348315701950357328207) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1873707680509041714111545162368841915611401355645823404782537959944354904901348315701950357328207 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH2)) = N3.frac (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH2)) = q11EdgeS002G039082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P03AtanDown ^ 2) 1 4 q11EdgeS002G039082P03AtanH2 q11EdgeS002G039082P03AtanH1 q11EdgeS002G039082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14c6505771e70e0b : q11EdgeS002G039082P03AtanH0 = N3.frac (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanH0_exact : hsum (-q11EdgeS002G039082P03AtanDown ^ 2) 0 6 = q11EdgeS002G039082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge8 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (-17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G039082P03AtanH0 = N3.frac (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14c6505771e70e0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G039082P03AtanH1 = N3.frac (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_722343e429bee129
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-17001977924330347297129 : Int) * (222404931091186516937365733985434130117672573491802717439656830861388716302065909436709068771012273 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-3781323728674565259789679262438274167024241998707937826241485881785020803782785183113717315556578612440287738210836664217 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH1) = N3.frac (-3781323728674565259789679262438274167024241998707937826241485881785020803782785183113717315556578612440287738210836664217) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-3781323728674565259789679262438274167024241998707937826241485881785020803782785183113717315556578612440287738210836664217 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH1)) = N3.frac (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G039082P03AtanDown ^ 2)) * q11EdgeS002G039082P03AtanH1)) = q11EdgeS002G039082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G039082P03AtanDown ^ 2) 0 5 q11EdgeS002G039082P03AtanH1 q11EdgeS002G039082P03AtanH0 q11EdgeS002G039082P03AtanH1_exact hBridge33
theorem q11EdgeS002G039082P03AtanP0_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G039082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G039082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9bc1c599817b6792 : q11EdgeS002G039082P03AtanP1 = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanP1_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G039082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP1 = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bc1c599817b6792
  have hBridge2 : q11EdgeS002G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge10 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17001977924330347297129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03AtanP0 * (q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17001977924330347297129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17001977924330347297129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P03AtanP0 * (q11EdgeS002G039082P03AtanDown ^ 2)) = q11EdgeS002G039082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03AtanDown ^ 2) 0 q11EdgeS002G039082P03AtanP0 q11EdgeS002G039082P03AtanP1 q11EdgeS002G039082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a767162e1ffe62a : q11EdgeS002G039082P03AtanP2 = N3.frac (289067253339416464682189782497112435811642641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanP2_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G039082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP2 = N3.frac (289067253339416464682189782497112435811642641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a767162e1ffe62a
  have hBridge2 : q11EdgeS002G039082P03AtanP1 = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bc1c599817b6792
  have hBridge3 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge10 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17001977924330347297129 : Int) * (17001977924330347297129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (289067253339416464682189782497112435811642641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03AtanP1 * (q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (289067253339416464682189782497112435811642641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (289067253339416464682189782497112435811642641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (289067253339416464682189782497112435811642641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P03AtanP1 * (q11EdgeS002G039082P03AtanDown ^ 2)) = q11EdgeS002G039082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03AtanDown ^ 2) 1 q11EdgeS002G039082P03AtanP1 q11EdgeS002G039082P03AtanP2 q11EdgeS002G039082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50cf075828ed40b3 : q11EdgeS002G039082P03AtanP3 = N3.frac (4914715059923566597397896486340109310048356689876646935803993277689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanP3_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G039082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP3 = N3.frac (4914715059923566597397896486340109310048356689876646935803993277689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50cf075828ed40b3
  have hBridge2 : q11EdgeS002G039082P03AtanP2 = N3.frac (289067253339416464682189782497112435811642641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a767162e1ffe62a
  have hBridge3 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge10 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (289067253339416464682189782497112435811642641 : Int) * (17001977924330347297129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4914715059923566597397896486340109310048356689876646935803993277689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03AtanP2 * (q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (4914715059923566597397896486340109310048356689876646935803993277689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4914715059923566597397896486340109310048356689876646935803993277689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4914715059923566597397896486340109310048356689876646935803993277689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P03AtanP2 * (q11EdgeS002G039082P03AtanDown ^ 2)) = q11EdgeS002G039082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03AtanDown ^ 2) 2 q11EdgeS002G039082P03AtanP2 q11EdgeS002G039082P03AtanP3 q11EdgeS002G039082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73be52f93116b861 : q11EdgeS002G039082P03AtanP4 = N3.frac (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanP4_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G039082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP4 = N3.frac (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73be52f93116b861
  have hBridge2 : q11EdgeS002G039082P03AtanP3 = N3.frac (4914715059923566597397896486340109310048356689876646935803993277689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50cf075828ed40b3
  have hBridge3 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge10 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4914715059923566597397896486340109310048356689876646935803993277689 : Int) * (17001977924330347297129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03AtanP3 * (q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P03AtanP3 * (q11EdgeS002G039082P03AtanDown ^ 2)) = q11EdgeS002G039082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03AtanDown ^ 2) 3 q11EdgeS002G039082P03AtanP3 q11EdgeS002G039082P03AtanP4 q11EdgeS002G039082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c6ffb353f99b559 : q11EdgeS002G039082P03AtanP5 = N3.frac (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanP5_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G039082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP5 = N3.frac (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c6ffb353f99b559
  have hBridge2 : q11EdgeS002G039082P03AtanP4 = N3.frac (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73be52f93116b861
  have hBridge3 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge10 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83559876953194379252507773399571728474001612993757349158470594489973048893445446689454881 : Int) * (17001977924330347297129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03AtanP4 * (q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P03AtanP4 * (q11EdgeS002G039082P03AtanDown ^ 2)) = q11EdgeS002G039082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03AtanDown ^ 2) 4 q11EdgeS002G039082P03AtanP4 q11EdgeS002G039082P03AtanP5 q11EdgeS002G039082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64c306ea06a255ef : q11EdgeS002G039082P03AtanP6 = N3.frac (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanP6_exact : (q11EdgeS002G039082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G039082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G039082P03AtanP6 = N3.frac (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64c306ea06a255ef
  have hBridge2 : q11EdgeS002G039082P03AtanP5 = N3.frac (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c6ffb353f99b559
  have hBridge3 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130391632877 : Int) * (130391632877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17001977924330347297129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G039082P03AtanDown ^ 2) = (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanDown) := pow_two q11EdgeS002G039082P03AtanDown
  have hBridge10 : (q11EdgeS002G039082P03AtanDown ^ 2) = N3.frac (17001977924330347297129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1420683183317970996831940367806533856907108156287803120804351051366258500226520509906435837994120524964746336649 : Int) * (17001977924330347297129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G039082P03AtanP5 * (q11EdgeS002G039082P03AtanDown ^ 2)) = N3.frac (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G039082P03AtanP5 * (q11EdgeS002G039082P03AtanDown ^ 2)) = q11EdgeS002G039082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G039082P03AtanDown ^ 2) 5 q11EdgeS002G039082P03AtanP5 q11EdgeS002G039082P03AtanP6 q11EdgeS002G039082P03AtanP5_exact hBridge19
def q11EdgeS002G039082P03AtanSeries : QI := ⟨((1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Rat) / (4095 * 2 ^ 520)), ((1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G039082P03AtanShifted : QI := ⟨((1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Rat) / (4095 * 2 ^ 520)), ((1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G039082P03AtanPositive : QI := ⟨((389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437 : Rat) / (78105926513671875 * 2 ^ 520)), ((389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G039082P03AtanValue : QI := ⟨((1597323349797 : Rat) / 1099511627776), ((199665418725 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_d6dd05c362d68408 : q11EdgeS002G039082P03AtanSeries.lo = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_337c5af4fba57c44 : q11EdgeS002G039082P03AtanSeries.hi = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanSeries_exact : atser q11EdgeS002G039082P03AtanRatio = q11EdgeS002G039082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G039082P03AtanRatio q11EdgeS002G039082P03AtanDown q11EdgeS002G039082P03AtanUp q11EdgeS002G039082P03AtanH0 q11EdgeS002G039082P03AtanP6 q11EdgeS002G039082P03AtanSeries
    q11EdgeS002G039082P03AtanDown_exact q11EdgeS002G039082P03AtanUp_exact q11EdgeS002G039082P03AtanH0_exact q11EdgeS002G039082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03AtanDown = N3.frac (130391632877) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G039082P03AtanUp = N3.frac (65195816439) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G039082P03AtanH0 = N3.frac (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14c6505771e70e0b
  have hBridge7 : q11EdgeS002G039082P03AtanP6 = N3.frac (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64c306ea06a255ef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130391632877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130391632877 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G039082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (130391632877 : Int) * (809627387868701640481824859918510466246833082742497468715416211428518980131522191125224568967686838289869211433204623749223 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (105568637126140227784353748525506368851539159388857894266842343430841658585135898720378909531015189094197492725543908307527600730004571 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanH0) = N3.frac (105568637126140227784353748525506368851539159388857894266842343430841658585135898720378909531015189094197492725543908307527600730004571) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130391632877 : Int) * (24154424120239506810294639412506974260454622377900861277431227965662325497570363646941797707790351555009125934381736656999101465180721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) = N3.frac (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) / (13 : Rat)) = N3.frac (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((105568637126140227784353748525506368851539159388857894266842343430841658585135898720378909531015189094197492725543908307527600730004571 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanH0) - ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) / (13 : Rat))) = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((105568637126140227784353748525506368851539159388857894266842343430841658585135898720378909531015189094197492725543908307527600730004571 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3149534802241623477319479906476704349971287700216917861588917922513937508429271212127421730500599642843516019220562998153120110766717371090164317 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1659120465124131894894348870812246566753293413432161116561743195718056141829945773866683475584766870856762693748296697138086594781187881898028479991752206856303 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanH0) + ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) / (13 : Rat))) = N3.frac (1659120465124131894894348870812246566753293413432161116561743195718056141829945773866683475584766870856762693748296697138086594781187881898028479991752206856303) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65195816439 : Int) * 1099511627776 - (130391632877 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G039082P03AtanUp - q11EdgeS002G039082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1659120465124131894894348870812246566753293413432161116561743195718056141829945773866683475584766870856762693748296697138086594781187881898028479991752206856303 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanH0) + ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P03AtanUp - q11EdgeS002G039082P03AtanDown)) = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G039082P03AtanSeries.lo = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6dd05c362d68408
  have hBridge52 : q11EdgeS002G039082P03AtanSeries.hi = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_337c5af4fba57c44
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanH0) - ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) / (13 : Rat))) = q11EdgeS002G039082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanH0) + ((q11EdgeS002G039082P03AtanDown * q11EdgeS002G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G039082P03AtanUp - q11EdgeS002G039082P03AtanDown)) = q11EdgeS002G039082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_893ad25019513034 : q11EdgeS002G039082P03AtanShifted.lo = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21fe441ac1f57b9f : q11EdgeS002G039082P03AtanShifted.hi = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanShifted_exact : atanS q11EdgeS002G039082P03AtanReduced = q11EdgeS002G039082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G039082P03AtanReduced q11EdgeS002G039082P03AtanRatio q11EdgeS002G039082P03AtanIndex q11EdgeS002G039082P03AtanSeries q11EdgeS002G039082P03AtanShifted
    q11EdgeS002G039082P03AtanIndex_exact q11EdgeS002G039082P03AtanRatio_exact q11EdgeS002G039082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03AtanSeries.lo = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6dd05c362d68408
  have hBridge5 : q11EdgeS002G039082P03AtanSeries.hi = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_337c5af4fba57c44
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G039082P03AtanSeries.lo) = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G039082P03AtanSeries.hi) = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G039082P03AtanShifted.lo = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_893ad25019513034
  have hBridge17 : q11EdgeS002G039082P03AtanShifted.hi = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21fe441ac1f57b9f
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G039082P03AtanSeries.lo) = q11EdgeS002G039082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G039082P03AtanSeries.hi) = q11EdgeS002G039082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G039082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_48f3e9f1f1f54cac : q11EdgeS002G039082P03AtanPositive.lo = N3.frac (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a12d533489100315 : q11EdgeS002G039082P03AtanPositive.hi = N3.frac (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G039082P03AtanPositive_exact : atanP q11EdgeS002G039082P03AtanMagnitude = q11EdgeS002G039082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G039082P03AtanMagnitude q11EdgeS002G039082P03AtanReduced q11EdgeS002G039082P03AtanShifted q11EdgeS002G039082P03AtanPositive
    q11EdgeS002G039082P03AtanReduced_exact q11EdgeS002G039082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03AtanMagnitude = N3.frac (554640977715418815039) (65775150456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65775150456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65775150456249999999 rfl
  have hInt7 : (1 : Int) * 65775150456250000000 < (554640977715418815039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488865827259168815038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G039082P03AtanShifted.lo = N3.frac (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_893ad25019513034
  have hBridge24 : q11EdgeS002G039082P03AtanShifted.hi = N3.frac (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21fe441ac1f57b9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1659120465136915455207892858999754207409296429454201625955956252580824389579611671137150415799159524348807693370196188421028754901944741358435165520081465127023 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P03AtanShifted.hi) = N3.frac (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1659120465122147687968936648021535294412213089691679205310606537465255123538761993236373034721126595166547315973305282045977640092351416228245448047965403336593 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P03AtanShifted.lo) = N3.frac (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G039082P03AtanPositive.lo = N3.frac (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48f3e9f1f1f54cac
  have hBridge46 : q11EdgeS002G039082P03AtanPositive.hi = N3.frac (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a12d533489100315
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G039082P03AtanShifted.hi) = q11EdgeS002G039082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G039082P03AtanShifted.lo) = q11EdgeS002G039082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G039082P03AtanValue_exact : atanI q11EdgeS002G039082P03AtanArgument = q11EdgeS002G039082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G039082P03AtanArgument q11EdgeS002G039082P03AtanMagnitude q11EdgeS002G039082P03AtanPositive q11EdgeS002G039082P03AtanValue
    q11EdgeS002G039082P03AtanMagnitude_exact q11EdgeS002G039082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03AtanArgument = N3.frac (554640977715418815039) (65775150456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65775150456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65775150456249999999 rfl
  have hInt7 : (0 : Int) * 65775150456250000000 ≤ (554640977715418815039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554640977715418815039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G039082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G039082P03AtanPositive.lo = N3.frac (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48f3e9f1f1f54cac
  have hBridge10 : q11EdgeS002G039082P03AtanPositive.hi = N3.frac (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a12d533489100315
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1597323349797 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253738303945655260732545689283285077922226221703584609757011746689071478117965825713797685334544411935007141785441007265093071762175148844395898668190854603646613522703450112 rfl
  have hInt13 : (389470660827144051085639492503649250797323935593724025965815238313400257743988121758111713285208296388952171616819711148715780075034485317218443484465140117826870019965687437 : Int) * 1099511627776 < ((1597323349797 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14352386841038758421534546886895292644316761867342396501669816358001879807577020331142135226947138535650477644606162550561821548932864846671707741379039796353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G039082P03AtanPositive.lo) = N3.frac (1597323349797) 1099511627776 := root129_rdn_cert (1597323349797 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1597323349800 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27259449853226339170673850248249953403602106539807830735819683759732124944228987877486605532436189547772128590172713209007340216598413182872050586408808976898041201645584383 rfl
  have hInt17 : (389470660827425723893509109527571332362307504723536613393090811261871066825438116752545867403137114767703260364190670380695745014103539165758649512912542326755192365978380659 : Int) * 1099511627776 ≤ (1597323349800 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 240831240933467679983406385921930417162940877031119175522861879287341232981313858167453215029055360922885490839874456606647553094509600508195555823161085423101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G039082P03AtanPositive.hi) = N3.frac (1597323349800) 1099511627776 := root129_rup_cert (1597323349800 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G039082P03AtanValue.lo = N3.frac (1597323349797) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G039082P03AtanValue.hi = N3.frac (199665418725) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1597323349797 : Int) * 1099511627776 = (1597323349797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G039082P03AtanPositive.lo) = q11EdgeS002G039082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1597323349800 : Int) * 137438953472 = (199665418725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G039082P03AtanPositive.hi) = q11EdgeS002G039082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G039082P03 : EV := ⟨⟨((-494287887747 : Rat) / 1099511627776), ((-247143943869 : Rat) / 549755813888)⟩, ⟨((314618062225 : Rat) / 549755813888), ((314618062227 : Rat) / 549755813888)⟩, ⟨((1597323349797 : Rat) / 1099511627776), ((199665418725 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G039082P03AtU_exact : edge q11EdgeS002G039082P03U q11EdgeS002G039082Y = q11EdgeS002G039082P03 := by
  refine q11Edge082_exact q11EdgeS002G039082P03U q11EdgeS002G039082Y q11EdgeS002G039082P03LogArgument q11EdgeS002G039082P03AtanArgument q11EdgeS002G039082P03LogValue q11EdgeS002G039082P03AtanValue q11EdgeS002G039082P03
    q11EdgeS002G039082P03LogArgument_exact q11EdgeS002G039082P03AtanArgument_exact q11EdgeS002G039082P03LogValue_exact q11EdgeS002G039082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G039082P03U = N3.frac (554640977715418815039) (315139992627168711250) := rfl
  have hBridge5 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := rfl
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
  have hInt17 : 0 < (315139992627168711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315139992627168711249 rfl
  have hInt18 : (0 : Int) * 315139992627168711250 ≤ (554640977715418815039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554640977715418815039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G039082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252111994101734969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252111994101734968 rfl
  have hInt22 : (0 : Int) * 252111994101734969 ≤ (52620120365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52620120365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G039082P03LogValue.lo = N3.frac (314618062225) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G039082P03LogValue.hi = N3.frac (314618062227) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314618062225 : Int) * (549755813888 : Int) = (314618062225 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) = N3.frac (314618062225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (314618062227 : Int) * (549755813888 : Int) = (314618062227 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) = N3.frac (314618062227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G039082P03AtanValue.lo = N3.frac (1597323349797) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G039082P03AtanValue.hi = N3.frac (199665418725) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314618062225 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-235137751663 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) - (1 : Rat)) = N3.frac (-235137751663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (554640977715418815039 : Int) * (-235137751663 : Int) * (173250043135407454194331811840000 : Int) = (-130417032480171666416678111659857 : Int) * 315139992627168711250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) - (1 : Rat))) = N3.frac (-130417032480171666416678111659857) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52620120365000000 : Int) * (1597323349797 : Int) * (4331251078385186354858295296 : Int) = (1313302295752236536186015625 : Int) * 252111994101734969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.lo) = N3.frac (1313302295752236536186015625) (4331251078385186354858295296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331251078385186354858295296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5974139418462326006701096960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130417032480171666416678111659857 : Int) * 4331251078385186354858295296 + (1313302295752236536186015625 : Int) * 173250043135407454194331811840000) * (5974139418462326006701096960000 : Int) = (-2685687608623524309284051264133 : Int) * 173250043135407454194331811840000 * 4331251078385186354858295296 := rfl
  have hBridge57 : ((q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.lo)) = N3.frac (-2685687608623524309284051264133) (5974139418462326006701096960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((314618062227 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-235137751661 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) - (1 : Rat)) = N3.frac (-235137751661) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315139992627168711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (554640977715418815039 : Int) * (-235137751661 : Int) * (173250043135407454194331811840000 : Int) = (-130417032479062384461247274029779 : Int) * 315139992627168711250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) - (1 : Rat))) = N3.frac (-130417032479062384461247274029779) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252111994101734969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (541406384798148294357286912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52620120365000000 : Int) * (199665418725 : Int) * (541406384798148294357286912 : Int) = (164162786969337888041015625 : Int) * 252111994101734969 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.hi) = N3.frac (164162786969337888041015625) (541406384798148294357286912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (541406384798148294357286912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173250043135407454194331811840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130417032479062384461247274029779 : Int) * 541406384798148294357286912 + (164162786969337888041015625 : Int) * 173250043135407454194331811840000) * (173250043135407454194331811840000 : Int) = (-77884940648874260288122274029779 : Int) * 173250043135407454194331811840000 * 541406384798148294357286912 := rfl
  have hBridge77 : ((q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.hi)) = N3.frac (-77884940648874260288122274029779) (173250043135407454194331811840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5974139418462326006701096960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-494287887747 : Int) * 5974139418462326006701096960000 ≤ (-2685687608623524309284051264133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2350028481977309363537593761792 rfl
  have hInt80 : (-2685687608623524309284051264133 : Int) * 1099511627776 < ((-494287887747 : Int)+1) * 5974139418462326006701096960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3624110936485016643163503198207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.lo))) = N3.frac (-494287887747) 1099511627776 := root129_rdn_cert (-494287887747 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173250043135407454194331811840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-494287887738 : Int)-1) * 173250043135407454194331811840000 < (-77884940648874260288122274029779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10299703490431023881351642218495 rfl
  have hInt84 : (-77884940648874260288122274029779 : Int) * 1099511627776 ≤ (-494287887738 : Int) * 173250043135407454194331811840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162950339644976430312980169621504 rfl
  have hBridge85 : (rup ((q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.hi))) = N3.frac (-494287887738) 1099511627776 := root129_rup_cert (-494287887738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G039082P03.g.lo = N3.frac (-494287887747) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-494287887747 : Int) * 1099511627776 = (-494287887747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.lo))) = q11EdgeS002G039082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G039082P03.g.hi = N3.frac (-247143943869) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-494287887738 : Int) * 549755813888 = (-247143943869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G039082Y * q11EdgeS002G039082P03AtanValue.hi))) = q11EdgeS002G039082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G039082P03.l.lo = N3.frac (314618062225) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314618062225 : Int) * 549755813888 = (314618062225 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.lo) = q11EdgeS002G039082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G039082P03.l.hi = N3.frac (314618062227) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (314618062227 : Int) * 549755813888 = (314618062227 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G039082P03LogValue.hi) = q11EdgeS002G039082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G039082P03.a.lo = N3.frac (1597323349797) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1597323349797 : Int) * 1099511627776 = (1597323349797 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G039082P03AtanValue.lo = q11EdgeS002G039082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G039082P03.a.hi = N3.frac (199665418725) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (199665418725 : Int) * 137438953472 = (199665418725 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G039082P03AtanValue.hi = q11EdgeS002G039082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G039082P03_exact : edge (q11EdgeS002G039082X - pinnedEdge 3) q11EdgeS002G039082Y = q11EdgeS002G039082P03 := by
  rw [q11EdgeS002G039082P03U_exact]
  exact q11EdgeS002G039082P03AtU_exact

end Li2Lean.P0.Q11Data
end
