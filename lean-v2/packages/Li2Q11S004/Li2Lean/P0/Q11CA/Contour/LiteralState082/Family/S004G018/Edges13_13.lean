/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G018.Coordinates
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
def q11EdgeS004G018082F04U : Rat := ((9398454701399947078429 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082F04LogArgument : Rat := ((89484486856273832654085084155001892677108041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082F04AtanArgument : Rat := ((9398454701399947078429 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082F04U_exact : q11EdgeS004G018082X + frequencyEdge 4 = q11EdgeS004G018082F04U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 2 + (9 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (9398454701399947078429 : Int) * 1425974688813266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G018082X + frequencyEdge 4) = N3.frac (9398454701399947078429) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082F04U = N3.frac (9398454701399947078429) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9398454701399947078429 : Int) * 1425974688813266605000 = (9398454701399947078429 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X + frequencyEdge 4) = q11EdgeS004G018082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082F04LogArgument_exact : q11EdgeS004G018082F04U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082F04LogArgument := by
  have hBridge1 : q11EdgeS004G018082F04U = N3.frac (9398454701399947078429) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9398454701399947078429 : Int) * (9398454701399947078429 : Int) * (2033403813136092531312791050808226025000000 : Int) = (88330950774266768399984459155001892677108041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082F04U * q11EdgeS004G018082F04U) = N3.frac (88330950774266768399984459155001892677108041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04U ^ 2) = (q11EdgeS004G018082F04U * q11EdgeS004G018082F04U) := pow_two q11EdgeS004G018082F04U
  have hBridge8 : (q11EdgeS004G018082F04U ^ 2) = N3.frac (88330950774266768399984459155001892677108041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((88330950774266768399984459155001892677108041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (89484486856273832654085084155001892677108041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082F04U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (89484486856273832654085084155001892677108041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082F04LogArgument = N3.frac (89484486856273832654085084155001892677108041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89484486856273832654085084155001892677108041 : Int) * 2033403813136092531312791050808226025000000 = (89484486856273832654085084155001892677108041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082F04U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082F04AtanArgument_exact : q11EdgeS004G018082F04U / q11EdgeS004G018082Y = q11EdgeS004G018082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G018082F04U = N3.frac (9398454701399947078429) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9398454701399947078429 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (9398454701399947078429 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082F04U / q11EdgeS004G018082Y) = N3.frac (9398454701399947078429) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082F04AtanArgument = N3.frac (9398454701399947078429) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9398454701399947078429 : Int) * 1074027970775000000000 = (9398454701399947078429 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082F04U / q11EdgeS004G018082Y) = q11EdgeS004G018082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082F04LogK : Int := 6
def q11EdgeS004G018082F04LogDown : Rat := ((756038602985 : Rat) / 1099511627776)
def q11EdgeS004G018082F04LogUp : Rat := ((378019301493 : Rat) / 549755813888)
def q11EdgeS004G018082F04LogY : Rat := ((-343473024791 : Rat) / 1855550230761)
theorem q11EdgeS004G018082F04LogK_exact : logRed q11EdgeS004G018082F04LogArgument = q11EdgeS004G018082F04LogK := by
  have hBridge1 : q11EdgeS004G018082F04LogArgument = N3.frac (89484486856273832654085084155001892677108041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-192095326567154622258681059205919388770439 : Int) * 89484486856273832654085084155001892677108041 + (8453584877879693247747261963923758596070934 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082F04LogArgument.num = (89484486856273832654085084155001892677108041 : Int) ∧ q11EdgeS004G018082F04LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (-192095326567154622258681059205919388770439) (8453584877879693247747261963923758596070934) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 89484486856273832654085084155001892677108041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (89484486856273832654085084155001892677108041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 89484486856273832654085084155001892677108041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (130137844040709922004018627251726465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89484486856273832654085084155001892677108041 : Int) * 1 * (130137844040709922004018627251726465600000000 : Int) = (89484486856273832654085084155001892677108041 : Int) * 2033403813136092531312791050808226025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082F04LogArgument / pow2z (6 : Int)) = N3.frac (89484486856273832654085084155001892677108041) (130137844040709922004018627251726465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (130137844040709922004018627251726465600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130137844040709922004018627251726465599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (89484486856273832654085084155001892677108041 : Int) * 3 ≤ (4 : Int) * 130137844040709922004018627251726465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252097915594018190053819256541900184368675877 rfl
  have hBridge42 : (q11EdgeS004G018082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (130137844040709922004018627251726465600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130137844040709922004018627251726465599999999 rfl
  have hInt45 : (2 : Int) * 130137844040709922004018627251726465600000000 ≤ (89484486856273832654085084155001892677108041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8177772487401653954217997961552746831324123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 140 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G018082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 89484486856273832654085084155001892677108041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G018082F04LogDown_exact : rdn (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK) = q11EdgeS004G018082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogArgument = N3.frac (89484486856273832654085084155001892677108041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (130137844040709922004018627251726465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89484486856273832654085084155001892677108041 : Int) * 1 * (130137844040709922004018627251726465600000000 : Int) = (89484486856273832654085084155001892677108041 : Int) * 2033403813136092531312791050808226025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK) = N3.frac (89484486856273832654085084155001892677108041) (130137844040709922004018627251726465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (130137844040709922004018627251726465600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (756038602985 : Int) * 130137844040709922004018627251726465600000000 ≤ (89484486856273832654085084155001892677108041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23581799940758711955349528192256716128546816 rfl
  have hInt18 : (89484486856273832654085084155001892677108041 : Int) * 1099511627776 < ((756038602985 : Int)+1) * 130137844040709922004018627251726465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106556044099951210048669099059469749471453183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK)) = N3.frac (756038602985) 1099511627776 := root129_rdn_cert (756038602985 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F04LogDown = N3.frac (756038602985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (756038602985 : Int) * 1099511627776 = (756038602985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK)) = q11EdgeS004G018082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F04LogUp_exact : rup (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK) = q11EdgeS004G018082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogArgument = N3.frac (89484486856273832654085084155001892677108041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (130137844040709922004018627251726465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89484486856273832654085084155001892677108041 : Int) * 1 * (130137844040709922004018627251726465600000000 : Int) = (89484486856273832654085084155001892677108041 : Int) * 2033403813136092531312791050808226025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK) = N3.frac (89484486856273832654085084155001892677108041) (130137844040709922004018627251726465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (130137844040709922004018627251726465600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((756038602986 : Int)-1) * 130137844040709922004018627251726465600000000 < (89484486856273832654085084155001892677108041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23581799940758711955349528192256716128546815 rfl
  have hInt18 : (89484486856273832654085084155001892677108041 : Int) * 1099511627776 ≤ (756038602986 : Int) * 130137844040709922004018627251726465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106556044099951210048669099059469749471453184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK)) = N3.frac (756038602986) 1099511627776 := root129_rup_cert (756038602986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082F04LogUp = N3.frac (378019301493) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (756038602986 : Int) * 549755813888 = (378019301493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082F04LogArgument / pow2z q11EdgeS004G018082F04LogK)) = q11EdgeS004G018082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082F04LogY_exact : logCoordinate q11EdgeS004G018082F04LogDown = q11EdgeS004G018082F04LogY := by
  have hBridge1 : q11EdgeS004G018082F04LogDown = N3.frac (756038602985) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((756038602985 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-343473024791 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082F04LogDown - (1 : Rat)) = N3.frac (-343473024791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((756038602985 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1855550230761 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082F04LogDown + (1 : Rat)) = N3.frac (1855550230761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-343473024791 : Int) * 1099511627776 * (1855550230761 : Int) = (-343473024791 : Int) * 1099511627776 * (1855550230761 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082F04LogDown - (1 : Rat)) / (q11EdgeS004G018082F04LogDown + (1 : Rat))) = N3.frac (-343473024791) (1855550230761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082F04LogDown = ((q11EdgeS004G018082F04LogDown - (1 : Rat)) / (q11EdgeS004G018082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082F04LogDown = N3.frac (-343473024791) (1855550230761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt23 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-343473024791 : Int) * 1855550230761 = (-343473024791 : Int) * 1855550230761 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082F04LogDown = q11EdgeS004G018082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082F04LogH0 : Rat := ((62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884 : Rat) / 62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795)
def q11EdgeS004G018082F04LogH1 : Rat := ((6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169 : Rat) / 18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395)
def q11EdgeS004G018082F04LogH2 : Rat := ((1073967212853181063220892434402363536774494028177831996151649664157829591584 : Rat) / 5238123907129115049600841797170115239836626484903148203402180550882334631995)
def q11EdgeS004G018082F04LogH3 : Rat := ((44658135226123520750062613262753628163176046531677 : Rat) / 304270839115109726452218612299560242641624841751119)
def q11EdgeS004G018082F04LogH4 : Rat := ((1442055433943737554161980 : Rat) / 12624577749216401285676777)
def q11EdgeS004G018082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F04LogP1 : Rat := ((117973718759078900593681 : Rat) / 3443066658877200350639121)
def q11EdgeS004G018082F04LogP2 : Rat := ((13917798317846244892978687078427441214257129761 : Rat) / 11854708017471807524112413466216632830193175652641)
def q11EdgeS004G018082F04LogP3 : Rat := ((1641934424495174308158518175030798858517743936054469501658529953640241 : Rat) / 40816549925681415970915650367559339531194492090154401584952056240641568561)
def q11EdgeS004G018082F04LogP4 : Rat := ((193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121 : Rat) / 140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881)
def q11EdgeS004G018082F04LogP5 : Rat := ((22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401 : Rat) / 483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601)
def q11EdgeS004G018082F04LogP6 : Rat := ((2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081 : Rat) / 1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721)
theorem q11EdgeS004G018082F04LogH6_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 6 0 = q11EdgeS004G018082F04LogH6 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082F04LogH5_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 5 1 = q11EdgeS004G018082F04LogH5 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117973718759078900593681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3443066658877200350639121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH6)) = q11EdgeS004G018082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 5 0 q11EdgeS004G018082F04LogH6 q11EdgeS004G018082F04LogH5 q11EdgeS004G018082F04LogH6_exact hBridge32
theorem q11EdgeS004G018082F04LogH4_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 4 2 = q11EdgeS004G018082F04LogH4 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH4 = N3.frac (1442055433943737554161980) (12624577749216401285676777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37873733247649203857030331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117973718759078900593681 : Int) * (1 : Int) * (37873733247649203857030331 : Int) = (117973718759078900593681 : Int) * 3443066658877200350639121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH5) = N3.frac (117973718759078900593681) (37873733247649203857030331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37873733247649203857030331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12624577749216401285676777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37873733247649203857030331 + (117973718759078900593681 : Int) * 9) * (12624577749216401285676777 : Int) = (1442055433943737554161980 : Int) * 9 * 37873733247649203857030331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH5)) = N3.frac (1442055433943737554161980) (12624577749216401285676777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12624577749216401285676777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12624577749216401285676777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1442055433943737554161980 : Int) * 12624577749216401285676777 = (1442055433943737554161980 : Int) * 12624577749216401285676777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH5)) = q11EdgeS004G018082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 4 1 q11EdgeS004G018082F04LogH5 q11EdgeS004G018082F04LogH4 q11EdgeS004G018082F04LogH5_exact hBridge32
theorem q11EdgeS004G018082F04LogH3_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 3 3 = q11EdgeS004G018082F04LogH3 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH3 = N3.frac (44658135226123520750062613262753628163176046531677) (304270839115109726452218612299560242641624841751119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F04LogH4 = N3.frac (1442055433943737554161980) (12624577749216401285676777) := rfl
  have hInt19 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12624577749216401285676777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43467262730729960921745516042794320377374977393017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117973718759078900593681 : Int) * (1442055433943737554161980 : Int) * (43467262730729960921745516042794320377374977393017 : Int) = (170124642199079975473871031422758255114438448380 : Int) * 3443066658877200350639121 * 12624577749216401285676777 := rfl
  have hBridge23 : ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH4) = N3.frac (170124642199079975473871031422758255114438448380) (43467262730729960921745516042794320377374977393017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43467262730729960921745516042794320377374977393017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304270839115109726452218612299560242641624841751119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43467262730729960921745516042794320377374977393017 + (170124642199079975473871031422758255114438448380 : Int) * 7) * (304270839115109726452218612299560242641624841751119 : Int) = (44658135226123520750062613262753628163176046531677 : Int) * 7 * 43467262730729960921745516042794320377374977393017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH4)) = N3.frac (44658135226123520750062613262753628163176046531677) (304270839115109726452218612299560242641624841751119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304270839115109726452218612299560242641624841751119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304270839115109726452218612299560242641624841751119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44658135226123520750062613262753628163176046531677 : Int) * 304270839115109726452218612299560242641624841751119 = (44658135226123520750062613262753628163176046531677 : Int) * 304270839115109726452218612299560242641624841751119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH4)) = q11EdgeS004G018082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 3 2 q11EdgeS004G018082F04LogH4 q11EdgeS004G018082F04LogH3 q11EdgeS004G018082F04LogH4_exact hBridge32
theorem q11EdgeS004G018082F04LogH2_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 2 4 = q11EdgeS004G018082F04LogH2 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH2 = N3.frac (1073967212853181063220892434402363536774494028177831996151649664157829591584) (5238123907129115049600841797170115239836626484903148203402180550882334631995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F04LogH3 = N3.frac (44658135226123520750062613262753628163176046531677) (304270839115109726452218612299560242641624841751119) := rfl
  have hInt19 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304270839115109726452218612299560242641624841751119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1047624781425823009920168359434023047967325296980629640680436110176466926399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117973718759078900593681 : Int) * (44658135226123520750062613262753628163176046531677 : Int) * (1047624781425823009920168359434023047967325296980629640680436110176466926399 : Int) = (5268486285471610660144814993668097761433746239440471094242710796272533037 : Int) * 3443066658877200350639121 * 304270839115109726452218612299560242641624841751119 := rfl
  have hBridge23 : ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH3) = N3.frac (5268486285471610660144814993668097761433746239440471094242710796272533037) (1047624781425823009920168359434023047967325296980629640680436110176466926399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1047624781425823009920168359434023047967325296980629640680436110176466926399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5238123907129115049600841797170115239836626484903148203402180550882334631995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1047624781425823009920168359434023047967325296980629640680436110176466926399 + (5268486285471610660144814993668097761433746239440471094242710796272533037 : Int) * 5) * (5238123907129115049600841797170115239836626484903148203402180550882334631995 : Int) = (1073967212853181063220892434402363536774494028177831996151649664157829591584 : Int) * 5 * 1047624781425823009920168359434023047967325296980629640680436110176466926399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH3)) = N3.frac (1073967212853181063220892434402363536774494028177831996151649664157829591584) (5238123907129115049600841797170115239836626484903148203402180550882334631995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5238123907129115049600841797170115239836626484903148203402180550882334631995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5238123907129115049600841797170115239836626484903148203402180550882334631995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1073967212853181063220892434402363536774494028177831996151649664157829591584 : Int) * 5238123907129115049600841797170115239836626484903148203402180550882334631995 = (1073967212853181063220892434402363536774494028177831996151649664157829591584 : Int) * 5238123907129115049600841797170115239836626484903148203402180550882334631995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH3)) = q11EdgeS004G018082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 2 3 q11EdgeS004G018082F04LogH3 q11EdgeS004G018082F04LogH2 q11EdgeS004G018082F04LogH3_exact hBridge32
theorem q11EdgeS004G018082F04LogH1_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 1 5 = q11EdgeS004G018082F04LogH1 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH1 = N3.frac (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169) (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F04LogH2 = N3.frac (1073967212853181063220892434402363536774494028177831996151649664157829591584) (5238123907129115049600841797170115239836626484903148203402180550882334631995) := rfl
  have hInt19 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5238123907129115049600841797170115239836626484903148203402180550882334631995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117973718759078900593681 : Int) * (1073967212853181063220892434402363536774494028177831996151649664157829591584 : Int) * (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) = (126699905925613009361614207628952807339427700316257667606987907880392433291188226345916407361180704 : Int) * 3443066658877200350639121 * 5238123907129115049600841797170115239836626484903148203402180550882334631995 := rfl
  have hBridge23 : ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH2) = N3.frac (126699905925613009361614207628952807339427700316257667606987907880392433291188226345916407361180704) (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 + (126699905925613009361614207628952807339427700316257667606987907880392433291188226345916407361180704 : Int) * 3) * (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) = (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169 : Int) * 3 * 18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH2)) = N3.frac (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169) (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169 : Int) * 18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 = (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169 : Int) * 18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH2)) = q11EdgeS004G018082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 1 4 q11EdgeS004G018082F04LogH2 q11EdgeS004G018082F04LogH1 q11EdgeS004G018082F04LogH2_exact hBridge32
theorem q11EdgeS004G018082F04LogH0_exact : hsum (q11EdgeS004G018082F04LogY ^ 2) 0 6 = q11EdgeS004G018082F04LogH0 := by
  have hBridge1 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt2 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge6 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge8 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082F04LogH0 = N3.frac (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884) (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082F04LogH1 = N3.frac (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169) (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395) := rfl
  have hInt19 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117973718759078900593681 : Int) * (6138436499160222561478779809934824627568546275497575619587849872888088368466010328537117670889606169 : Int) * (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) = (724174181172392962431801017261779240981045930305059696952251052497674909030053437307972270892210575958355170169146380018089 : Int) * 3443066658877200350639121 * 18035209779703828656351496806917615460687355725543953855942585895023087805524466306573603790585276395 := rfl
  have hBridge23 : ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH1) = N3.frac (724174181172392962431801017261779240981045930305059696952251052497674909030053437307972270892210575958355170169146380018089) (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 + (724174181172392962431801017261779240981045930305059696952251052497674909030053437307972270892210575958355170169146380018089 : Int) * 1) * (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) = (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884 : Int) * 1 * 62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH1)) = N3.frac (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884) (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884 : Int) * 62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 = (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884 : Int) * 62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082F04LogY ^ 2) * q11EdgeS004G018082F04LogH1)) = q11EdgeS004G018082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 0 5 q11EdgeS004G018082F04LogH1 q11EdgeS004G018082F04LogH0 q11EdgeS004G018082F04LogH1_exact hBridge32
theorem q11EdgeS004G018082F04LogP0_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F04LogP0 := by
  have hBridge1 : q11EdgeS004G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082F04LogP1_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F04LogP1 := by
  have hBridge1 : q11EdgeS004G018082F04LogP1 = N3.frac (117973718759078900593681) (3443066658877200350639121) := rfl
  have hBridge2 : q11EdgeS004G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt4 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge8 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge10 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (117973718759078900593681 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1 * 3443066658877200350639121 := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogP0 * (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117973718759078900593681 : Int) * 3443066658877200350639121 = (117973718759078900593681 : Int) * 3443066658877200350639121 := rfl
  have hBridge19 : (q11EdgeS004G018082F04LogP0 * (q11EdgeS004G018082F04LogY ^ 2)) = q11EdgeS004G018082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 0 q11EdgeS004G018082F04LogP0 q11EdgeS004G018082F04LogP1 q11EdgeS004G018082F04LogP0_exact hBridge19
theorem q11EdgeS004G018082F04LogP2_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F04LogP2 := by
  have hBridge1 : q11EdgeS004G018082F04LogP2 = N3.frac (13917798317846244892978687078427441214257129761) (11854708017471807524112413466216632830193175652641) := rfl
  have hBridge2 : q11EdgeS004G018082F04LogP1 = N3.frac (117973718759078900593681) (3443066658877200350639121) := rfl
  have hBridge3 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt4 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge8 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge10 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge9.trans hBridge8
  have hInt11 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11854708017471807524112413466216632830193175652641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117973718759078900593681 : Int) * (117973718759078900593681 : Int) * (11854708017471807524112413466216632830193175652641 : Int) = (13917798317846244892978687078427441214257129761 : Int) * 3443066658877200350639121 * 3443066658877200350639121 := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogP1 * (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (13917798317846244892978687078427441214257129761) (11854708017471807524112413466216632830193175652641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11854708017471807524112413466216632830193175652641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11854708017471807524112413466216632830193175652641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13917798317846244892978687078427441214257129761 : Int) * 11854708017471807524112413466216632830193175652641 = (13917798317846244892978687078427441214257129761 : Int) * 11854708017471807524112413466216632830193175652641 := rfl
  have hBridge19 : (q11EdgeS004G018082F04LogP1 * (q11EdgeS004G018082F04LogY ^ 2)) = q11EdgeS004G018082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 1 q11EdgeS004G018082F04LogP1 q11EdgeS004G018082F04LogP2 q11EdgeS004G018082F04LogP1_exact hBridge19
theorem q11EdgeS004G018082F04LogP3_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F04LogP3 := by
  have hBridge1 : q11EdgeS004G018082F04LogP3 = N3.frac (1641934424495174308158518175030798858517743936054469501658529953640241) (40816549925681415970915650367559339531194492090154401584952056240641568561) := rfl
  have hBridge2 : q11EdgeS004G018082F04LogP2 = N3.frac (13917798317846244892978687078427441214257129761) (11854708017471807524112413466216632830193175652641) := rfl
  have hBridge3 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt4 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge8 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge10 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge9.trans hBridge8
  have hInt11 : (11854708017471807524112413466216632830193175652641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40816549925681415970915650367559339531194492090154401584952056240641568561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13917798317846244892978687078427441214257129761 : Int) * (117973718759078900593681 : Int) * (40816549925681415970915650367559339531194492090154401584952056240641568561 : Int) = (1641934424495174308158518175030798858517743936054469501658529953640241 : Int) * 11854708017471807524112413466216632830193175652641 * 3443066658877200350639121 := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogP2 * (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (1641934424495174308158518175030798858517743936054469501658529953640241) (40816549925681415970915650367559339531194492090154401584952056240641568561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40816549925681415970915650367559339531194492090154401584952056240641568561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40816549925681415970915650367559339531194492090154401584952056240641568561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1641934424495174308158518175030798858517743936054469501658529953640241 : Int) * 40816549925681415970915650367559339531194492090154401584952056240641568561 = (1641934424495174308158518175030798858517743936054469501658529953640241 : Int) * 40816549925681415970915650367559339531194492090154401584952056240641568561 := rfl
  have hBridge19 : (q11EdgeS004G018082F04LogP2 * (q11EdgeS004G018082F04LogY ^ 2)) = q11EdgeS004G018082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 2 q11EdgeS004G018082F04LogP2 q11EdgeS004G018082F04LogP3 q11EdgeS004G018082F04LogP2_exact hBridge19
theorem q11EdgeS004G018082F04LogP4_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F04LogP4 := by
  have hBridge1 : q11EdgeS004G018082F04LogP4 = N3.frac (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121) (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881) := rfl
  have hBridge2 : q11EdgeS004G018082F04LogP3 = N3.frac (1641934424495174308158518175030798858517743936054469501658529953640241) (40816549925681415970915650367559339531194492090154401584952056240641568561) := rfl
  have hBridge3 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt4 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge8 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge10 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge9.trans hBridge8
  have hInt11 : (40816549925681415970915650367559339531194492090154401584952056240641568561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1641934424495174308158518175030798858517743936054469501658529953640241 : Int) * (117973718759078900593681 : Int) * (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 : Int) = (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121 : Int) * 40816549925681415970915650367559339531194492090154401584952056240641568561 * 3443066658877200350639121 := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogP3 * (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121) (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121 : Int) * 140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 = (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121 : Int) * 140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 := rfl
  have hBridge19 : (q11EdgeS004G018082F04LogP3 * (q11EdgeS004G018082F04LogY ^ 2)) = q11EdgeS004G018082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 3 q11EdgeS004G018082F04LogP3 q11EdgeS004G018082F04LogP4 q11EdgeS004G018082F04LogP3_exact hBridge19
theorem q11EdgeS004G018082F04LogP5_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F04LogP5 := by
  have hBridge1 : q11EdgeS004G018082F04LogP5 = N3.frac (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401) (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601) := rfl
  have hBridge2 : q11EdgeS004G018082F04LogP4 = N3.frac (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121) (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881) := rfl
  have hBridge3 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt4 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge8 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge10 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge9.trans hBridge8
  have hInt11 : (140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193705110016243763984253362692906686223737713423664412213833732148565466226460855421991917121 : Int) * (117973718759078900593681 : Int) * (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 : Int) = (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401 : Int) * 140534102179510353166375299794163237356005369289952887189163006974205879004086750440833276290274881 * 3443066658877200350639121 := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogP4 * (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401) (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401 : Int) * 483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 = (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401 : Int) * 483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 := rfl
  have hBridge19 : (q11EdgeS004G018082F04LogP4 * (q11EdgeS004G018082F04LogY ^ 2)) = q11EdgeS004G018082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 4 q11EdgeS004G018082F04LogP4 q11EdgeS004G018082F04LogP5 q11EdgeS004G018082F04LogP4_exact hBridge19
theorem q11EdgeS004G018082F04LogP6_exact : (q11EdgeS004G018082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F04LogP6 := by
  have hBridge1 : q11EdgeS004G018082F04LogP6 = N3.frac (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081) (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721) := rfl
  have hBridge2 : q11EdgeS004G018082F04LogP5 = N3.frac (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401) (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601) := rfl
  have hBridge3 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hInt4 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge8 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge10 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge9.trans hBridge8
  have hInt11 : (483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22852112171252779182045204567464967921041883707655711671295821850880382506887751712454397010288393242883430248312401 : Int) * (117973718759078900593681 : Int) * (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 : Int) = (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081 : Int) * 483868281649513791461572061981276563186644030816780307237075919991718013164604224397203839843979904707989329585325122219601 * 3443066658877200350639121 := rfl
  have hBridge15 : (q11EdgeS004G018082F04LogP5 * (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081) (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081 : Int) * 1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 = (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081 : Int) * 1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 := rfl
  have hBridge19 : (q11EdgeS004G018082F04LogP5 * (q11EdgeS004G018082F04LogY ^ 2)) = q11EdgeS004G018082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04LogY ^ 2) 5 q11EdgeS004G018082F04LogP5 q11EdgeS004G018082F04LogP6 q11EdgeS004G018082F04LogP5_exact hBridge19
def q11EdgeS004G018082F04LogPositive : QI := ⟨((4160941374351 : Rat) / 1099511627776), ((2080470687859 : Rat) / 549755813888)⟩
theorem q11EdgeS004G018082F04LogPositive_exact : logPos q11EdgeS004G018082F04LogArgument q11EdgeS004G018082F04LogK = q11EdgeS004G018082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082F04LogArgument q11EdgeS004G018082F04LogK q11EdgeS004G018082F04LogDown q11EdgeS004G018082F04LogUp q11EdgeS004G018082F04LogY q11EdgeS004G018082F04LogH0 q11EdgeS004G018082F04LogP6 q11EdgeS004G018082F04LogPositive
    q11EdgeS004G018082F04LogDown_exact q11EdgeS004G018082F04LogUp_exact q11EdgeS004G018082F04LogY_exact q11EdgeS004G018082F04LogH0_exact q11EdgeS004G018082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04LogDown = N3.frac (756038602985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082F04LogUp = N3.frac (378019301493) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082F04LogY = N3.frac (-343473024791) (1855550230761) := rfl
  have hBridge7 : q11EdgeS004G018082F04LogH0 = N3.frac (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884) (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795) := rfl
  have hBridge8 : q11EdgeS004G018082F04LogP6 = N3.frac (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081) (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (756038602985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756038602984 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1855550230761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855550230760 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-343473024791 : Int) * 1 < (0 : Int) * 1855550230761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343473024790 rfl
  have hBridge16 : q11EdgeS004G018082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082F04LogY) = N3.frac (343473024791) (1855550230761) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-343473024791) (1855550230761))
  have hInt18 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-343473024791 : Int) * (62820603659526662866666882304858938183267029885125199125710327451434819931820928901615798384202965013483652466952537064866884 : Int) * (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) = (-21577182758134186798128173193435493294379213057106545401443914826211399754962950842397331518374602744851976213054817071501369623246921244 : Int) * 1855550230761 * 62096429478354269904235081287597158942285983954820139428758076398937145022790875464307826113310754437525297296783390684848795 := rfl
  have hBridge22 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0) = N3.frac (-21577182758134186798128173193435493294379213057106545401443914826211399754962950842397331518374602744851976213054817071501369623246921244) (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21577182758134186798128173193435493294379213057106545401443914826211399754962950842397331518374602744851976213054817071501369623246921244 : Int) * (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) = (-43154365516268373596256346386870986588758426114213090802887829652422799509925901684794663036749205489703952426109634143002739246493842488 : Int) * 1 * 115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) = N3.frac (-43154365516268373596256346386870986588758426114213090802887829652422799509925901684794663036749205489703952426109634143002739246493842488) (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3091329516592119449995458553354257983045129259126665419603853582615022177124483604932258856475641528412969554170339982042895527426976571373279572010312823588681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343473024791 : Int) * (2695948654342299261136907676285718931318104185572698928866047737223144883488528275339225481186433310243676404027487821420899960687254538081 : Int) * (3091329516592119449995458553354257983045129259126665419603853582615022177124483604932258856475641528412969554170339982042895527426976571373279572010312823588681 : Int) = (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * 1855550230761 * 1665990747835643603618606310108079683217673185919637500257273792539281904000028108098284930940859895755543720042745062789470557552187351498463610721 := rfl
  have hBridge32 : ((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) = N3.frac (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071) (3091329516592119449995458553354257983045129259126665419603853582615022177124483604932258856475641528412969554170339982042895527426976571373279572010312823588681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1855550230761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-343473024791 : Int) * (-343473024791 : Int) * (3443066658877200350639121 : Int) = (117973718759078900593681 : Int) * 1855550230761 * 1855550230761 := rfl
  have hBridge37 : (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) = N3.frac (117973718759078900593681) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082F04LogY ^ 2) = (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogY) := pow_two q11EdgeS004G018082F04LogY
  have hBridge39 : (q11EdgeS004G018082F04LogY ^ 2) = N3.frac (117973718759078900593681) (3443066658877200350639121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3443066658877200350639121 - (117973718759078900593681 : Int) * 1) * (3443066658877200350639121 : Int) = (3325092940118121450045440 : Int) * 1 * 3443066658877200350639121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2)) = N3.frac (3325092940118121450045440) (3443066658877200350639121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3091329516592119449995458553354257983045129259126665419603853582615022177124483604932258856475641528412969554170339982042895527426976571373279572010312823588681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3443066658877200350639121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2985407768594069672662503174170589898694495691690710092628663102966461431624086917962583527203896910131933827067841115524785973471629146281023260308763668643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3325092940118121450045440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * 3443066658877200350639121 * (2985407768594069672662503174170589898694495691690710092628663102966461431624086917962583527203896910131933827067841115524785973471629146281023260308763668643840 : Int) = (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * 3091329516592119449995458553354257983045129259126665419603853582615022177124483604932258856475641528412969554170339982042895527426976571373279572010312823588681 * (3325092940118121450045440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))) = N3.frac (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071) (2985407768594069672662503174170589898694495691690710092628663102966461431624086917962583527203896910131933827067841115524785973471629146281023260308763668643840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2985407768594069672662503174170589898694495691690710092628663102966461431624086917962583527203896910131933827067841115524785973471629146281023260308763668643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * (1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 : Int) = (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * 1 * 2985407768594069672662503174170589898694495691690710092628663102966461431624086917962583527203896910131933827067841115524785973471629146281023260308763668643840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2)))) = N3.frac (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071) (1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G018082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G018082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((378019301493 : Int) * 1099511627776 - (756038602985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G018082F04LogUp - q11EdgeS004G018082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (756038602985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (756038602985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (756038602985 : Int) = (1 : Int) * 1099511627776 * (756038602985 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082F04LogUp - q11EdgeS004G018082F04LogDown) / q11EdgeS004G018082F04LogDown) = N3.frac (1) (756038602985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43154365516268373596256346386870986588758426114213090802887829652422799509925901684794663036749205489703952426109634143002739246493842488 : Int) * 1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 - (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * 115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995) * (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 : Int) = (-43047682905327158328319606896443184222005749374731563895506547076926107922579614302785686570477508181983020008389380697497637601799356614149143143048191966383883 : Int) * 115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 * 1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) = N3.frac (-43047682905327158328319606896443184222005749374731563895506547076926107922579614302785686570477508181983020008389380697497637601799356614149143143048191966383883) (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43047682905327158328319606896443184222005749374731563895506547076926107922579614302785686570477508181983020008389380697497637601799356614149143143048191966383883 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840) * (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 : Int) = (41481671230843076397745974775635242377116951511082632350960613464685147817745418271954520650011145877961403531001773870511684025351514088875495788706322903385954600725975461093 : Int) * 114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogK : Rat) * L2.lo)) = N3.frac (41481671230843076397745974775635242377116951511082632350960613464685147817745418271954520650011145877961403531001773870511684025351514088875495788706322903385954600725975461093) (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43154365516268373596256346386870986588758426114213090802887829652422799509925901684794663036749205489703952426109634143002739246493842488 : Int) * 1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 + (925985638988175643920418073141962941295881225238332483727187159965434696065440078879694267634286712462194459771515056732351353042664303356022566566071 : Int) * 115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995) * (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 : Int) = (-43047682762725369924140557732698800958143456415165855208803344582939285287902671108707914423004590966302866289211433892684318865017248245578840426220716715208949 : Int) * 115223044047994428375313082454392501282566752208222453115282243381690287342174131572041599763692032130253070156821550088303199388642782995 * 1492703884297034836331251587085294949347247845845355046314331551483230715812043458981291763601948455065966913533920557762392986735814573140511630154381834321920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) = N3.frac (-43047682762725369924140557732698800958143456415165855208803344582939285287902671108707914423004590966302866289211433892684318865017248245578840426220716715208949) (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (756038602985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22987639818174336479501274441113542219947616826018467713240705892841753023505469268311893159470006208015890468422376589540851995731544426363879104377480248557568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-43047682762725369924140557732698800958143456415165855208803344582939285287902671108707914423004590966302866289211433892684318865017248245578840426220716715208949 : Int) * 756038602985 + (1 : Int) * 114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840) * (22987639818174336479501274441113542219947616826018467713240705892841753023505469268311893159470006208015890468422376589540851995731544426363879104377480248557568 : Int) = (-8609536552514668606415667682009091600346357553985234288772227241727946060395989111971210953057010676500309868276423775491356159372742664964335609793368819249201 : Int) * 114938199090871682397506372205567711099738084130092338566203529464208765117527346341559465797350031040079452342111882947704259978657722131819395521887401242787840 * 756038602985 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogUp - q11EdgeS004G018082F04LogDown) / q11EdgeS004G018082F04LogDown)) = N3.frac (-8609536552514668606415667682009091600346357553985234288772227241727946060395989111971210953057010676500309868276423775491356159372742664964335609793368819249201) (22987639818174336479501274441113542219947616826018467713240705892841753023505469268311893159470006208015890468422376589540851995731544426363879104377480248557568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22987639818174336479501274441113542219947616826018467713240705892841753023505469268311893159470006208015890468422376589540851995731544426363879104377480248557568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8609536552514668606415667682009091600346357553985234288772227241727946060395989111971210953057010676500309868276423775491356159372742664964335609793368819249201 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 22987639818174336479501274441113542219947616826018467713240705892841753023505469268311893159470006208015890468422376589540851995731544426363879104377480248557568) * (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 : Int) = (41481671244457141119514439596586986105245289355744230434289226686146151278819950773148033032127236545450534262755253065751831951585598655660706460508204140695295494770024190747 : Int) * 22987639818174336479501274441113542219947616826018467713240705892841753023505469268311893159470006208015890468422376589540851995731544426363879104377480248557568 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogUp - q11EdgeS004G018082F04LogDown) / q11EdgeS004G018082F04LogDown)) + ((q11EdgeS004G018082F04LogK : Rat) * L2.hi)) = N3.frac (41481671244457141119514439596586986105245289355744230434289226686146151278819950773148033032127236545450534262755253065751831951585598655660706460508204140695295494770024190747) (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4160941374351 : Int) * 10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 ≤ (41481671230843076397745974775635242377116951511082632350960613464685147817745418271954520650011145877961403531001773870511684025351514088875495788706322903385954600725975461093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9641537640320191144045175403009504311301260154953746651169114452316108699084887751343505286607185351348999347191107223058652817185798855236104101950108635853430551796586119168 rfl
  have hInt115 : (41481671230843076397745974775635242377116951511082632350960613464685147817745418271954520650011145877961403531001773870511684025351514088875495788706322903385954600725975461093 : Int) * 1099511627776 < ((4160941374351 : Int)+1) * 10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319823204375060549442599656267811887022760624664739616512343969792423740864848494914225750279986493140999693613935324902034818107944481614958245641997348146569448203413880831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogK : Rat) * L2.lo))) = N3.frac (4160941374351) 1099511627776 := root129_rdn_cert (4160941374351 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4160941375718 : Int)-1) * 10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 < (41481671244457141119514439596586986105245289355744230434289226686146151278819950773148033032127236545450534262755253065751831951585598655660706460508204140695295494770024190747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5245086666067674508988580490183118817826015674226716443600002244489880173240637394557070111306939435544230317348544309428438645179169832657879504159683351908592739131087388671 rfl
  have hInt119 : (41481671244457141119514439596586986105245289355744230434289226686146151278819950773148033032127236545450534262755253065751831951585598655660706460508204140695295494770024190747 : Int) * 1099511627776 ≤ (4160941375718 : Int) * 10961360844695251693487775059277316198324020779618486267681458422108532439949736246257731036887171844489999040805042547960687635293743336851062347592105984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5716274178627577184499194569094197380498005105391769824081456177618652266709098851700660925580232408945768723456498238532248990114573504193182843432422632091407260868912611328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogUp - q11EdgeS004G018082F04LogDown) / q11EdgeS004G018082F04LogDown)) + ((q11EdgeS004G018082F04LogK : Rat) * L2.hi))) = N3.frac (4160941375718) 1099511627776 := root129_rup_cert (4160941375718 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082F04LogPositive.lo = N3.frac (4160941374351) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082F04LogPositive.hi = N3.frac (2080470687859) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4160941374351 : Int) * 1099511627776 = (4160941374351 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogK : Rat) * L2.lo))) = q11EdgeS004G018082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4160941375718 : Int) * 549755813888 = (2080470687859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082F04LogY * q11EdgeS004G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082F04LogY) * q11EdgeS004G018082F04LogP6) / ((1 : Rat) - (q11EdgeS004G018082F04LogY ^ 2))))) + ((q11EdgeS004G018082F04LogUp - q11EdgeS004G018082F04LogDown) / q11EdgeS004G018082F04LogDown)) + ((q11EdgeS004G018082F04LogK : Rat) * L2.hi))) = q11EdgeS004G018082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082F04LogValue : QI := ⟨((4160941374351 : Rat) / 1099511627776), ((2080470687859 : Rat) / 549755813888)⟩
theorem q11EdgeS004G018082F04LogValue_exact : logI q11EdgeS004G018082F04LogArgument = q11EdgeS004G018082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082F04LogArgument q11EdgeS004G018082F04LogK q11EdgeS004G018082F04LogPositive q11EdgeS004G018082F04LogValue q11EdgeS004G018082F04LogK_exact q11EdgeS004G018082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04LogArgument = N3.frac (89484486856273832654085084155001892677108041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (89484486856273832654085084155001892677108041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89484486856273832654085084155001892677108040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F04LogPositive.lo = N3.frac (4160941374351) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082F04LogPositive.hi = N3.frac (2080470687859) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G018082F04LogValue.lo = N3.frac (4160941374351) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082F04LogValue.hi = N3.frac (2080470687859) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4160941374351 : Int) * 1099511627776 = (4160941374351 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082F04LogPositive.lo = q11EdgeS004G018082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2080470687859 : Int) * 549755813888 = (2080470687859 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G018082F04LogPositive.hi = q11EdgeS004G018082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082F04AtanMagnitude : Rat := ((9398454701399947078429 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082F04AtanReduced : Rat := ((1074027970775000000000 : Rat) / 9398454701399947078429)
def q11EdgeS004G018082F04AtanRatio : Rat := ((1074027970775000000000 : Rat) / 9398454701399947078429)
def q11EdgeS004G018082F04AtanDown : Rat := ((125648979533 : Rat) / 1099511627776)
def q11EdgeS004G018082F04AtanUp : Rat := ((62824489767 : Rat) / 549755813888)
def q11EdgeS004G018082F04AtanIndex : Nat := 0
theorem q11EdgeS004G018082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082F04AtanArgument = q11EdgeS004G018082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082F04AtanArgument = N3.frac (9398454701399947078429) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (9398454701399947078429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9398454701399947078429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082F04AtanMagnitude = N3.frac (9398454701399947078429) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9398454701399947078429 : Int) * 1074027970775000000000 = (9398454701399947078429 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082F04AtanArgument = q11EdgeS004G018082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082F04AtanMagnitude = q11EdgeS004G018082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G018082F04AtanMagnitude = N3.frac (9398454701399947078429) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (9398454701399947078429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8324426730624947078428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (9398454701399947078429 : Int) = (1074027970775000000000 : Int) * 1 * (9398454701399947078429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082F04AtanMagnitude) = N3.frac (1074027970775000000000) (9398454701399947078429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082F04AtanReduced = N3.frac (1074027970775000000000) (9398454701399947078429) := rfl
  have hInt14 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 9398454701399947078429 = (1074027970775000000000 : Int) * 9398454701399947078429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082F04AtanMagnitude) = q11EdgeS004G018082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082F04AtanIndex_exact : atIdx q11EdgeS004G018082F04AtanReduced = q11EdgeS004G018082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G018082F04AtanReduced = N3.frac (1074027970775000000000) (9398454701399947078429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9398454701399947078429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9398454701399947078428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1074027970775000000000 : Int) * 8 < (1 : Int) * 9398454701399947078429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806230935199947078428 rfl
  have hBridge13 : q11EdgeS004G018082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G018082F04AtanIndex]
theorem q11EdgeS004G018082F04AtanRatio_exact : (q11EdgeS004G018082F04AtanReduced - (q11EdgeS004G018082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082F04AtanReduced * ((q11EdgeS004G018082F04AtanIndex : Rat) / 4)) = q11EdgeS004G018082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G018082F04AtanReduced = N3.frac (1074027970775000000000) (9398454701399947078429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G018082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G018082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G018082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 1 - (0 : Int) * 9398454701399947078429) * (9398454701399947078429 : Int) = (1074027970775000000000 : Int) * 9398454701399947078429 * 1 := rfl
  have hBridge16 : (q11EdgeS004G018082F04AtanReduced - ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1074027970775000000000) (9398454701399947078429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9398454701399947078429 * 1 := rfl
  have hBridge22 : (q11EdgeS004G018082F04AtanReduced * ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082F04AtanReduced * ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1074027970775000000000 : Int) * 1 * (9398454701399947078429 : Int) = (1074027970775000000000 : Int) * 9398454701399947078429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F04AtanReduced - ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F04AtanReduced * ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1074027970775000000000) (9398454701399947078429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082F04AtanRatio = N3.frac (1074027970775000000000) (9398454701399947078429) := rfl
  have hInt35 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9398454701399947078429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1074027970775000000000 : Int) * 9398454701399947078429 = (1074027970775000000000 : Int) * 9398454701399947078429 := rfl
  have hBridge38 : ((q11EdgeS004G018082F04AtanReduced - ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082F04AtanReduced * ((q11EdgeS004G018082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082F04AtanDown_exact : rdn q11EdgeS004G018082F04AtanRatio = q11EdgeS004G018082F04AtanDown := by
  have hBridge1 : q11EdgeS004G018082F04AtanRatio = N3.frac (1074027970775000000000) (9398454701399947078429) := rfl
  have hInt2 : 0 < (9398454701399947078429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125648979533 : Int) * 9398454701399947078429 ≤ (1074027970775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5744829341591433206343 rfl
  have hInt4 : (1074027970775000000000 : Int) * 1099511627776 < ((125648979533 : Int)+1) * 9398454701399947078429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3653625359808513872085 rfl
  have hBridge5 : (rdn q11EdgeS004G018082F04AtanRatio) = N3.frac (125648979533) 1099511627776 := root129_rdn_cert (125648979533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125648979533 : Int) * 1099511627776 = (125648979533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082F04AtanRatio) = q11EdgeS004G018082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082F04AtanUp_exact : rup q11EdgeS004G018082F04AtanRatio = q11EdgeS004G018082F04AtanUp := by
  have hBridge1 : q11EdgeS004G018082F04AtanRatio = N3.frac (1074027970775000000000) (9398454701399947078429) := rfl
  have hInt2 : 0 < (9398454701399947078429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125648979534 : Int)-1) * 9398454701399947078429 < (1074027970775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5744829341591433206342 rfl
  have hInt4 : (1074027970775000000000 : Int) * 1099511627776 ≤ (125648979534 : Int) * 9398454701399947078429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3653625359808513872086 rfl
  have hBridge5 : (rup q11EdgeS004G018082F04AtanRatio) = N3.frac (125648979534) 1099511627776 := root129_rup_cert (125648979534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082F04AtanUp = N3.frac (62824489767) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125648979534 : Int) * 549755813888 = (62824489767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082F04AtanRatio) = q11EdgeS004G018082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082F04AtanH0 : Rat := ((115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009 : Rat) / (45 * 2 ^ 400))
def q11EdgeS004G018082F04AtanH1 : Rat := ((31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999 : Rat) / (45 * 2 ^ 320))
def q11EdgeS004G018082F04AtanH2 : Rat := ((15754783183919931245797076624060620022283035580215340021797125718159535569 : Rat) / (45 * 2 ^ 240))
def q11EdgeS004G018082F04AtanH3 : Rat := ((13021339441093608848941739072248043550643105573229 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G018082F04AtanH4 : Rat := ((1196008638294705695062285 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G018082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082F04AtanP1 : Rat := ((15787666057684252898089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082F04AtanP2 : Rat := ((249250399548955439756595372958689195419851921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082F04AtanP3 : Rat := ((3935082072823282214291923049629324906441346941578590839067483878969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082F04AtanP4 : Rat := ((62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082F04AtanP5 : Rat := ((980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082F04AtanP6 : Rat := ((15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082F04AtanH6_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 6 0 = q11EdgeS004G018082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082F04AtanH5_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 5 1 = q11EdgeS004G018082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15787666057684252898089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH6)) = q11EdgeS004G018082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F04AtanDown ^ 2) 5 0 q11EdgeS004G018082F04AtanH6 q11EdgeS004G018082F04AtanH5 q11EdgeS004G018082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1645a921eba62419 : q11EdgeS004G018082F04AtanH4 = N3.frac (1196008638294705695062285) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanH4_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 4 2 = q11EdgeS004G018082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH4 = N3.frac (1196008638294705695062285) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1645a921eba62419
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15787666057684252898089 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1435242368880386627099 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH5) = N3.frac (-1435242368880386627099) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1435242368880386627099 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196008638294705695062285 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH5)) = N3.frac (1196008638294705695062285) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196008638294705695062285 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196008638294705695062285 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH5)) = q11EdgeS004G018082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F04AtanDown ^ 2) 4 1 q11EdgeS004G018082F04AtanH5 q11EdgeS004G018082F04AtanH4 q11EdgeS004G018082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92fa47b89f8c1b10 : q11EdgeS004G018082F04AtanH3 = N3.frac (13021339441093608848941739072248043550643105573229) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanH3_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 3 3 = q11EdgeS004G018082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH3 = N3.frac (13021339441093608848941739072248043550643105573229) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92fa47b89f8c1b10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F04AtanH4 = N3.frac (1196008638294705695062285) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1645a921eba62419
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15787666057684252898089 : Int) * (1196008638294705695062285 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-18882184983502487841632060314071946608612473365 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH4) = N3.frac (-18882184983502487841632060314071946608612473365) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-18882184983502487841632060314071946608612473365 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13021339441093608848941739072248043550643105573229 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH4)) = N3.frac (13021339441093608848941739072248043550643105573229) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13021339441093608848941739072248043550643105573229 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13021339441093608848941739072248043550643105573229 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH4)) = q11EdgeS004G018082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F04AtanDown ^ 2) 3 2 q11EdgeS004G018082F04AtanH4 q11EdgeS004G018082F04AtanH3 q11EdgeS004G018082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00b27a1d5cdb18f3 : q11EdgeS004G018082F04AtanH2 = N3.frac (15754783183919931245797076624060620022283035580215340021797125718159535569) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanH2_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 2 4 = q11EdgeS004G018082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH2 = N3.frac (15754783183919931245797076624060620022283035580215340021797125718159535569) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00b27a1d5cdb18f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F04AtanH3 = N3.frac (13021339441093608848941739072248043550643105573229) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92fa47b89f8c1b10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15787666057684252898089 : Int) * (13021339441093608848941739072248043550643105573229 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-29368079817105544090520176525129324032863898333046120259466018694808483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH3) = N3.frac (-29368079817105544090520176525129324032863898333046120259466018694808483) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-29368079817105544090520176525129324032863898333046120259466018694808483 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15754783183919931245797076624060620022283035580215340021797125718159535569 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH3)) = N3.frac (15754783183919931245797076624060620022283035580215340021797125718159535569) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15754783183919931245797076624060620022283035580215340021797125718159535569 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15754783183919931245797076624060620022283035580215340021797125718159535569 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH3)) = q11EdgeS004G018082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F04AtanDown ^ 2) 2 3 q11EdgeS004G018082F04AtanH3 q11EdgeS004G018082F04AtanH2 q11EdgeS004G018082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9c0d12a26b6e4a6 : q11EdgeS004G018082F04AtanH1 = N3.frac (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanH1_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 1 5 = q11EdgeS004G018082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH1 = N3.frac (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9c0d12a26b6e4a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F04AtanH2 = N3.frac (15754783183919931245797076624060620022283035580215340021797125718159535569) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00b27a1d5cdb18f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-15787666057684252898089 : Int) * (15754783183919931245797076624060620022283035580215340021797125718159535569 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-248731255718947342787405286185776274116989940074154411266822769881358279916246419061338527627641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH2) = N3.frac (-248731255718947342787405286185776274116989940074154411266822769881358279916246419061338527627641) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-248731255718947342787405286185776274116989940074154411266822769881358279916246419061338527627641 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH2)) = N3.frac (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH2)) = q11EdgeS004G018082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F04AtanDown ^ 2) 1 4 q11EdgeS004G018082F04AtanH2 q11EdgeS004G018082F04AtanH1 q11EdgeS004G018082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_337ffaaab10d7154 : q11EdgeS004G018082F04AtanH0 = N3.frac (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanH0_exact : hsum (-q11EdgeS004G018082F04AtanDown ^ 2) 0 6 = q11EdgeS004G018082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge8 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (-15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082F04AtanH0 = N3.frac (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_337ffaaab10d7154
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082F04AtanH1 = N3.frac (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9c0d12a26b6e4a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-15787666057684252898089 : Int) * (31791074283094703893137920306357505444923577895275637137938801347451937606793361831283092776420999 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-501906864396533000281729528798778362949820099528244232649654334629543401067570217739754209351506348347984072890906570911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH1) = N3.frac (-501906864396533000281729528798778362949820099528244232649654334629543401067570217739754209351506348347984072890906570911) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-501906864396533000281729528798778362949820099528244232649654334629543401067570217739754209351506348347984072890906570911 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH1)) = N3.frac (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082F04AtanDown ^ 2)) * q11EdgeS004G018082F04AtanH1)) = q11EdgeS004G018082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082F04AtanDown ^ 2) 0 5 q11EdgeS004G018082F04AtanH1 q11EdgeS004G018082F04AtanH0 q11EdgeS004G018082F04AtanH1_exact hBridge33
theorem q11EdgeS004G018082F04AtanP0_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6637a245eb57f2f0 : q11EdgeS004G018082F04AtanP1 = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanP1_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP1 = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6637a245eb57f2f0
  have hBridge2 : q11EdgeS004G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge10 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15787666057684252898089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04AtanP0 * (q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15787666057684252898089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15787666057684252898089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F04AtanP0 * (q11EdgeS004G018082F04AtanDown ^ 2)) = q11EdgeS004G018082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04AtanDown ^ 2) 0 q11EdgeS004G018082F04AtanP0 q11EdgeS004G018082F04AtanP1 q11EdgeS004G018082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_335530f687eeb4ec : q11EdgeS004G018082F04AtanP2 = N3.frac (249250399548955439756595372958689195419851921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanP2_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP2 = N3.frac (249250399548955439756595372958689195419851921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_335530f687eeb4ec
  have hBridge2 : q11EdgeS004G018082F04AtanP1 = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6637a245eb57f2f0
  have hBridge3 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge10 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15787666057684252898089 : Int) * (15787666057684252898089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (249250399548955439756595372958689195419851921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04AtanP1 * (q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (249250399548955439756595372958689195419851921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249250399548955439756595372958689195419851921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (249250399548955439756595372958689195419851921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F04AtanP1 * (q11EdgeS004G018082F04AtanDown ^ 2)) = q11EdgeS004G018082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04AtanDown ^ 2) 1 q11EdgeS004G018082F04AtanP1 q11EdgeS004G018082F04AtanP2 q11EdgeS004G018082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a14c384afbf96fc : q11EdgeS004G018082F04AtanP3 = N3.frac (3935082072823282214291923049629324906441346941578590839067483878969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanP3_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP3 = N3.frac (3935082072823282214291923049629324906441346941578590839067483878969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a14c384afbf96fc
  have hBridge2 : q11EdgeS004G018082F04AtanP2 = N3.frac (249250399548955439756595372958689195419851921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_335530f687eeb4ec
  have hBridge3 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge10 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249250399548955439756595372958689195419851921 : Int) * (15787666057684252898089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3935082072823282214291923049629324906441346941578590839067483878969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04AtanP2 * (q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (3935082072823282214291923049629324906441346941578590839067483878969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3935082072823282214291923049629324906441346941578590839067483878969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3935082072823282214291923049629324906441346941578590839067483878969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F04AtanP2 * (q11EdgeS004G018082F04AtanDown ^ 2)) = q11EdgeS004G018082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04AtanDown ^ 2) 2 q11EdgeS004G018082F04AtanP2 q11EdgeS004G018082F04AtanP3 q11EdgeS004G018082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a91689cb2b162f14 : q11EdgeS004G018082F04AtanP4 = N3.frac (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanP4_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP4 = N3.frac (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a91689cb2b162f14
  have hBridge2 : q11EdgeS004G018082F04AtanP3 = N3.frac (3935082072823282214291923049629324906441346941578590839067483878969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a14c384afbf96fc
  have hBridge3 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge10 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3935082072823282214291923049629324906441346941578590839067483878969 : Int) * (15787666057684252898089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04AtanP3 * (q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F04AtanP3 * (q11EdgeS004G018082F04AtanDown ^ 2)) = q11EdgeS004G018082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04AtanDown ^ 2) 3 q11EdgeS004G018082F04AtanP3 q11EdgeS004G018082F04AtanP4 q11EdgeS004G018082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_319327cd7cc3cbc7 : q11EdgeS004G018082F04AtanP5 = N3.frac (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanP5_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP5 = N3.frac (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_319327cd7cc3cbc7
  have hBridge2 : q11EdgeS004G018082F04AtanP4 = N3.frac (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a91689cb2b162f14
  have hBridge3 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge10 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62125761675313926086455794021371196739022598315354161016308732122582249501662825567390241 : Int) * (15787666057684252898089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04AtanP4 * (q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F04AtanP4 * (q11EdgeS004G018082F04AtanDown ^ 2)) = q11EdgeS004G018082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04AtanDown ^ 2) 4 q11EdgeS004G018082F04AtanP4 q11EdgeS004G018082F04AtanP5 q11EdgeS004G018082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13579c50cd8a945f : q11EdgeS004G018082F04AtanP6 = N3.frac (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanP6_exact : (q11EdgeS004G018082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G018082F04AtanP6 = N3.frac (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13579c50cd8a945f
  have hBridge2 : q11EdgeS004G018082F04AtanP5 = N3.frac (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_319327cd7cc3cbc7
  have hBridge3 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125648979533 : Int) * (125648979533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15787666057684252898089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082F04AtanDown ^ 2) = (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanDown) := pow_two q11EdgeS004G018082F04AtanDown
  have hBridge10 : (q11EdgeS004G018082F04AtanDown ^ 2) = N3.frac (15787666057684252898089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (980820778909134858166865068475703690383845043749568668905434007386231739196141428892780338327752995176666149449 : Int) * (15787666057684252898089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082F04AtanP5 * (q11EdgeS004G018082F04AtanDown ^ 2)) = N3.frac (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082F04AtanP5 * (q11EdgeS004G018082F04AtanDown ^ 2)) = q11EdgeS004G018082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082F04AtanDown ^ 2) 5 q11EdgeS004G018082F04AtanP5 q11EdgeS004G018082F04AtanP6 q11EdgeS004G018082F04AtanP5_exact hBridge19
def q11EdgeS004G018082F04AtanSeries : QI := ⟨((228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Rat) / (585 * 2 ^ 520)), ((228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS004G018082F04AtanShifted : QI := ⟨((228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Rat) / (585 * 2 ^ 520)), ((228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS004G018082F04AtanPositive : QI := ⟨((55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491 : Rat) / (11157989501953125 * 2 ^ 520)), ((55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS004G018082F04AtanValue : QI := ⟨((1602002561015 : Rat) / 1099511627776), ((1602002561017 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7efa2ba09df90dd3 : q11EdgeS004G018082F04AtanSeries.lo = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7141e85bd2704613 : q11EdgeS004G018082F04AtanSeries.hi = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanSeries_exact : atser q11EdgeS004G018082F04AtanRatio = q11EdgeS004G018082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082F04AtanRatio q11EdgeS004G018082F04AtanDown q11EdgeS004G018082F04AtanUp q11EdgeS004G018082F04AtanH0 q11EdgeS004G018082F04AtanP6 q11EdgeS004G018082F04AtanSeries
    q11EdgeS004G018082F04AtanDown_exact q11EdgeS004G018082F04AtanUp_exact q11EdgeS004G018082F04AtanH0_exact q11EdgeS004G018082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04AtanDown = N3.frac (125648979533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082F04AtanUp = N3.frac (62824489767) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082F04AtanH0 = N3.frac (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_337ffaaab10d7154
  have hBridge7 : q11EdgeS004G018082F04AtanP6 = N3.frac (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13579c50cd8a945f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (125648979533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125648979533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (125648979533 : Int) * (115699337649514353534234633211336755981886940577786813844730016709699599589690283540594286688254696066267658665882730631009 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (14537503708305485334612773643191014115938727515378322567213762909467792991423289634401098302749248657521600655409329306433802016138797 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanH0) = N3.frac (14537503708305485334612773643191014115938727515378322567213762909467792991423289634401098302749248657521600655409329306433802016138797) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (125648979533 : Int) * (15484870919855179347991010738369257274918987382181523614481733178107355437077364601803941827700244567980379796965850403902702640502961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) = N3.frac (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) / (13 : Rat)) = N3.frac (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((14537503708305485334612773643191014115938727515378322567213762909467792991423289634401098302749248657521600655409329306433802016138797 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanH0) - ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) / (13 : Rat))) = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((14537503708305485334612773643191014115938727515378322567213762909467792991423289634401098302749248657521600655409329306433802016138797 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1945658229280030313219766792933342025132707199816811509526771474498378146990090054189642181587430642181261168254528832899910467399941603514897213 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (228471926614368512889536731806807388297501891907862062833815375877726412812113656266479391560655470102115039096769467842405764112100907887798216918320788808121 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanH0) + ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) / (13 : Rat))) = N3.frac (228471926614368512889536731806807388297501891907862062833815375877726412812113656266479391560655470102115039096769467842405764112100907887798216918320788808121) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62824489767 : Int) * 1099511627776 - (125648979533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G018082F04AtanUp - q11EdgeS004G018082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((228471926614368512889536731806807388297501891907862062833815375877726412812113656266479391560655470102115039096769467842405764112100907887798216918320788808121 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanH0) + ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F04AtanUp - q11EdgeS004G018082F04AtanDown)) = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082F04AtanSeries.lo = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7efa2ba09df90dd3
  have hBridge52 : q11EdgeS004G018082F04AtanSeries.hi = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7141e85bd2704613
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanH0) - ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) / (13 : Rat))) = q11EdgeS004G018082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanH0) + ((q11EdgeS004G018082F04AtanDown * q11EdgeS004G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G018082F04AtanUp - q11EdgeS004G018082F04AtanDown)) = q11EdgeS004G018082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c2a1383651c662e7 : q11EdgeS004G018082F04AtanShifted.lo = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7bba86e264fd028 : q11EdgeS004G018082F04AtanShifted.hi = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanShifted_exact : atanS q11EdgeS004G018082F04AtanReduced = q11EdgeS004G018082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082F04AtanReduced q11EdgeS004G018082F04AtanRatio q11EdgeS004G018082F04AtanIndex q11EdgeS004G018082F04AtanSeries q11EdgeS004G018082F04AtanShifted
    q11EdgeS004G018082F04AtanIndex_exact q11EdgeS004G018082F04AtanRatio_exact q11EdgeS004G018082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04AtanSeries.lo = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7efa2ba09df90dd3
  have hBridge5 : q11EdgeS004G018082F04AtanSeries.hi = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7141e85bd2704613
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G018082F04AtanSeries.lo) = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G018082F04AtanSeries.hi) = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G018082F04AtanShifted.lo = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2a1383651c662e7
  have hBridge17 : q11EdgeS004G018082F04AtanShifted.hi = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7bba86e264fd028
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G018082F04AtanSeries.lo) = q11EdgeS004G018082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G018082F04AtanSeries.hi) = q11EdgeS004G018082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G018082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b81de3dd991191ec : q11EdgeS004G018082F04AtanPositive.lo = N3.frac (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22dec7e9cdb8aab6 : q11EdgeS004G018082F04AtanPositive.hi = N3.frac (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082F04AtanPositive_exact : atanP q11EdgeS004G018082F04AtanMagnitude = q11EdgeS004G018082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082F04AtanMagnitude q11EdgeS004G018082F04AtanReduced q11EdgeS004G018082F04AtanShifted q11EdgeS004G018082F04AtanPositive
    q11EdgeS004G018082F04AtanReduced_exact q11EdgeS004G018082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04AtanMagnitude = N3.frac (9398454701399947078429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (9398454701399947078429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8324426730624947078428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082F04AtanShifted.lo = N3.frac (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2a1383651c662e7
  have hBridge24 : q11EdgeS004G018082F04AtanShifted.hi = N3.frac (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7bba86e264fd028
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (228471926616194735791471587262165622676930894196724992747274384000979019633494498733688954448425849172407181899897966597111786986494744953570600565224968561081 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F04AtanShifted.hi) = N3.frac (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (228471926614193403648901529078617609286137891125600119185831862841869003379408802233250283455778402305772170338973154337262856517139915945732222174004448058951 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F04AtanShifted.lo) = N3.frac (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082F04AtanPositive.lo = N3.frac (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b81de3dd991191ec
  have hBridge46 : q11EdgeS004G018082F04AtanPositive.hi = N3.frac (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22dec7e9cdb8aab6
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082F04AtanShifted.hi) = q11EdgeS004G018082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082F04AtanShifted.lo) = q11EdgeS004G018082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082F04AtanValue_exact : atanI q11EdgeS004G018082F04AtanArgument = q11EdgeS004G018082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082F04AtanArgument q11EdgeS004G018082F04AtanMagnitude q11EdgeS004G018082F04AtanPositive q11EdgeS004G018082F04AtanValue
    q11EdgeS004G018082F04AtanMagnitude_exact q11EdgeS004G018082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04AtanArgument = N3.frac (9398454701399947078429) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (9398454701399947078429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9398454701399947078429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082F04AtanPositive.lo = N3.frac (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b81de3dd991191ec
  have hBridge10 : q11EdgeS004G018082F04AtanPositive.hi = N3.frac (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22dec7e9cdb8aab6
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1602002561015 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31567718966981406805958929005879983727688359833060496175957346000286012438040157026883951511241853346607856679374015901042222365935687540662780718675852646235230503243350016 rfl
  have hInt13 : (55801654164989259802208948333576531243660837785266780551587702972029469858859347256341702946656655747165824441459731222193680181215693747609883148525326928844390332093312491 : Int) * 1099511627776 < ((1602002561015 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6730951145403453073195390447002926353246352105643361860997163006438752979894535265250308568971225292057517524918436929765619535651171558061163054119846553764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS004G018082F04AtanPositive.lo) = N3.frac (1602002561015) 1099511627776 := root129_rdn_cert (1602002561015 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1602002561017 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35240026119696539108867034053813555572614307280721524614231423495559873691219061005901108674533356467770493393364904004567341990577684492384940292155089556699720171663654911 rfl
  have hInt17 : (55801654165027432183659788802202344348270404149360206514831169736204305071859169859748561922989635308835446005092547337506318012422299082134374826737876254667332865898697237 : Int) * 1099511627776 ≤ (1602002561017 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3058643992688320770287285399069354508320404657982333422723085511164891726715631286233151405679722170894880810927548826240499911009174606339003480640609643300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS004G018082F04AtanPositive.hi) = N3.frac (1602002561017) 1099511627776 := root129_rup_cert (1602002561017 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082F04AtanValue.lo = N3.frac (1602002561015) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082F04AtanValue.hi = N3.frac (1602002561017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602002561015 : Int) * 1099511627776 = (1602002561015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082F04AtanPositive.lo) = q11EdgeS004G018082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602002561017 : Int) * 1099511627776 = (1602002561017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082F04AtanPositive.hi) = q11EdgeS004G018082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082F04 : EV := ⟨⟨((7672011943341 : Rat) / 1099511627776), ((959001493481 : Rat) / 137438953472)⟩, ⟨((4160941374351 : Rat) / 2199023255552), ((2080470687859 : Rat) / 1099511627776)⟩, ⟨((1602002561015 : Rat) / 1099511627776), ((1602002561017 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082F04AtU_exact : edge q11EdgeS004G018082F04U q11EdgeS004G018082Y = q11EdgeS004G018082F04 := by
  refine q11Edge082_exact q11EdgeS004G018082F04U q11EdgeS004G018082Y q11EdgeS004G018082F04LogArgument q11EdgeS004G018082F04AtanArgument q11EdgeS004G018082F04LogValue q11EdgeS004G018082F04AtanValue q11EdgeS004G018082F04
    q11EdgeS004G018082F04LogArgument_exact q11EdgeS004G018082F04AtanArgument_exact q11EdgeS004G018082F04LogValue_exact q11EdgeS004G018082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082F04U = N3.frac (9398454701399947078429) (1425974688813266605000) := rfl
  have hBridge5 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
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
  have hInt17 : 0 < (1425974688813266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425974688813266604999 rfl
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (9398454701399947078429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9398454701399947078429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082F04LogValue.lo = N3.frac (4160941374351) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082F04LogValue.hi = N3.frac (2080470687859) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4160941374351 : Int) * (2199023255552 : Int) = (4160941374351 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) = N3.frac (4160941374351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2080470687859 : Int) * (1099511627776 : Int) = (2080470687859 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) = N3.frac (2080470687859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082F04AtanValue.lo = N3.frac (1602002561015) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082F04AtanValue.hi = N3.frac (1602002561017) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4160941374351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1961918118799 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) - (1 : Rat)) = N3.frac (1961918118799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9398454701399947078429 : Int) * (1961918118799 : Int) * (3135751502528899645134822440960000 : Int) = (18438998567388201443829579792286771 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) - (1 : Rat))) = N3.frac (18438998567388201443829579792286771) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1602002561015 : Int) * (4899611722701405695523160064 : Int) = (5376861124322792419801953125 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.lo) = N3.frac (5376861124322792419801953125) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((18438998567388201443829579792286771 : Int) * 4899611722701405695523160064 + (5376861124322792419801953125 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (21880189686954788592502829792286771 : Int) * 3135751502528899645134822440960000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.lo)) = N3.frac (21880189686954788592502829792286771) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2080470687859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (980959060083 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) - (1 : Rat)) = N3.frac (980959060083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9398454701399947078429 : Int) * (980959060083 : Int) * (1567875751264449822567411220480000 : Int) = (9219499290117944510321653724249607 : Int) * 1425974688813266605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) - (1 : Rat))) = N3.frac (9219499290117944510321653724249607) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (1602002561017 : Int) * (4899611722701405695523160064 : Int) = (5376861124329505094619296875 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.hi) = N3.frac (5376861124329505094619296875) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1567875751264449822567411220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((9219499290117944510321653724249607 : Int) * 4899611722701405695523160064 + (5376861124329505094619296875 : Int) * 1567875751264449822567411220480000) * (1567875751264449822567411220480000 : Int) = (10940094849903386140599828724249607 : Int) * 1567875751264449822567411220480000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.hi)) = N3.frac (10940094849903386140599828724249607) (1567875751264449822567411220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7672011943341 : Int) * 3135751502528899645134822440960000 ≤ (21880189686954788592502829792286771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103435375567943582988713953591296 rfl
  have hInt80 : (21880189686954788592502829792286771 : Int) * 1099511627776 < ((7672011943341 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3032316126960956062146108487368703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.lo))) = N3.frac (7672011943341) 1099511627776 := root129_rdn_cert (7672011943341 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1567875751264449822567411220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7672011947848 : Int)-1) * 1567875751264449822567411220480000 < (10940094849903386140599828724249607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656335344997985527478458391724031 rfl
  have hInt84 : (10940094849903386140599828724249607 : Int) * 1099511627776 ≤ (7672011947848 : Int) * 1567875751264449822567411220480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911540406266464295088952828755968 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.hi))) = N3.frac (7672011947848) 1099511627776 := root129_rup_cert (7672011947848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082F04.g.lo = N3.frac (7672011943341) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7672011943341 : Int) * 1099511627776 = (7672011943341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.lo))) = q11EdgeS004G018082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082F04.g.hi = N3.frac (959001493481) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7672011947848 : Int) * 137438953472 = (959001493481 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082F04AtanValue.hi))) = q11EdgeS004G018082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082F04.l.lo = N3.frac (4160941374351) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4160941374351 : Int) * 2199023255552 = (4160941374351 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.lo) = q11EdgeS004G018082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082F04.l.hi = N3.frac (2080470687859) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2080470687859 : Int) * 1099511627776 = (2080470687859 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082F04LogValue.hi) = q11EdgeS004G018082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082F04.a.lo = N3.frac (1602002561015) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1602002561015 : Int) * 1099511627776 = (1602002561015 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082F04AtanValue.lo = q11EdgeS004G018082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082F04.a.hi = N3.frac (1602002561017) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1602002561017 : Int) * 1099511627776 = (1602002561017 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082F04AtanValue.hi = q11EdgeS004G018082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082F04_exact : edge (q11EdgeS004G018082X + frequencyEdge 4) q11EdgeS004G018082Y = q11EdgeS004G018082F04 := by
  rw [q11EdgeS004G018082F04U_exact]
  exact q11EdgeS004G018082F04AtU_exact

end Li2Lean.P0.Q11Data
end
