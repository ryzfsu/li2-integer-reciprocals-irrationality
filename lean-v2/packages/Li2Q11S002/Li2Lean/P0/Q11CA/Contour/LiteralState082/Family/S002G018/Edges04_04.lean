/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082P04U : Rat := ((129003314001589492571 : Rat) / 78572607196634645000)
def q11EdgeS002G018082P04LogArgument : Rat := ((16825237593695175450078849574633264190041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082P04AtanArgument : Rat := ((129003314001589492571 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082P04U_exact : q11EdgeS002G018082X - pinnedEdge 4 = q11EdgeS002G018082P04U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (24 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (129003314001589492571 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 4) = N3.frac (129003314001589492571) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P04U = N3.frac (129003314001589492571) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129003314001589492571 : Int) * 78572607196634645000 = (129003314001589492571 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 4) = q11EdgeS002G018082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P04LogArgument_exact : q11EdgeS002G018082P04U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P04LogArgument := by
  have hBridge1 : q11EdgeS002G018082P04U = N3.frac (129003314001589492571) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129003314001589492571 : Int) * (129003314001589492571 : Int) * (6173654601676642407004213614276025000000 : Int) = (16641855023392695618477287074633264190041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082P04U * q11EdgeS002G018082P04U) = N3.frac (16641855023392695618477287074633264190041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04U ^ 2) = (q11EdgeS002G018082P04U * q11EdgeS002G018082P04U) := pow_two q11EdgeS002G018082P04U
  have hBridge8 : (q11EdgeS002G018082P04U ^ 2) = N3.frac (16641855023392695618477287074633264190041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16641855023392695618477287074633264190041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (16825237593695175450078849574633264190041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P04U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (16825237593695175450078849574633264190041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P04LogArgument = N3.frac (16825237593695175450078849574633264190041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16825237593695175450078849574633264190041 : Int) * 6173654601676642407004213614276025000000 = (16825237593695175450078849574633264190041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P04U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P04AtanArgument_exact : q11EdgeS002G018082P04U / q11EdgeS002G018082Y = q11EdgeS002G018082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P04U = N3.frac (129003314001589492571) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129003314001589492571 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (129003314001589492571 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P04U / q11EdgeS002G018082Y) = N3.frac (129003314001589492571) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P04AtanArgument = N3.frac (129003314001589492571) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129003314001589492571 : Int) * 13541882081250000000 = (129003314001589492571 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P04U / q11EdgeS002G018082Y) = q11EdgeS002G018082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P04LogK : Int := 2
def q11EdgeS002G018082P04LogDown : Rat := ((374566313795 : Rat) / 549755813888)
def q11EdgeS002G018082P04LogUp : Rat := ((749132627591 : Rat) / 1099511627776)
def q11EdgeS002G018082P04LogY : Rat := ((-175189500093 : Rat) / 924322127683)
theorem q11EdgeS002G018082P04LogK_exact : logRed q11EdgeS002G018082P04LogArgument = q11EdgeS002G018082P04LogK := by
  have hBridge1 : q11EdgeS002G018082P04LogArgument = N3.frac (16825237593695175450078849574633264190041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-833941338022266161503858055649169892439 : Int) * 16825237593695175450078849574633264190041 + (2272764198311009430390928598988560213377 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P04LogArgument.num = (16825237593695175450078849574633264190041 : Int) ∧ q11EdgeS002G018082P04LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-833941338022266161503858055649169892439) (2272764198311009430390928598988560213377) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16825237593695175450078849574633264190041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16825237593695175450078849574633264190041 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16825237593695175450078849574633264190041 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12347309203353284814008427228552050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16825237593695175450078849574633264190041 : Int) * 1 * (12347309203353284814008427228552050000000 : Int) = (16825237593695175450078849574633264190041 : Int) * 6173654601676642407004213614276025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P04LogArgument / pow2z (1 : Int)) = N3.frac (16825237593695175450078849574633264190041) (12347309203353284814008427228552050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12347309203353284814008427228552050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12347309203353284814008427228552049999999 rfl
  have hInt41 : (4 : Int) * 12347309203353284814008427228552050000000 < (16825237593695175450078849574633264190041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086475967672387094202839809691592570122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16825237593695175450078849574633264190041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G018082P04LogDown_exact : rdn (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK) = q11EdgeS002G018082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogArgument = N3.frac (16825237593695175450078849574633264190041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16825237593695175450078849574633264190041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (16825237593695175450078849574633264190041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK) = N3.frac (16825237593695175450078849574633264190041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24694618406706569628016854457104100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749132627590 : Int) * 24694618406706569628016854457104100000000 ≤ (16825237593695175450078849574633264190041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13259890322554263097468132666111118178816 rfl
  have hInt18 : (16825237593695175450078849574633264190041 : Int) * 1099511627776 < ((749132627590 : Int)+1) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11434728084152306530548721790992981821183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK)) = N3.frac (749132627590) 1099511627776 := root129_rdn_cert (749132627590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P04LogDown = N3.frac (374566313795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749132627590 : Int) * 549755813888 = (374566313795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK)) = q11EdgeS002G018082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P04LogUp_exact : rup (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK) = q11EdgeS002G018082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogArgument = N3.frac (16825237593695175450078849574633264190041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16825237593695175450078849574633264190041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (16825237593695175450078849574633264190041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK) = N3.frac (16825237593695175450078849574633264190041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24694618406706569628016854457104100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749132627591 : Int)-1) * 24694618406706569628016854457104100000000 < (16825237593695175450078849574633264190041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13259890322554263097468132666111118178815 rfl
  have hInt18 : (16825237593695175450078849574633264190041 : Int) * 1099511627776 ≤ (749132627591 : Int) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11434728084152306530548721790992981821184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK)) = N3.frac (749132627591) 1099511627776 := root129_rup_cert (749132627591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P04LogUp = N3.frac (749132627591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749132627591 : Int) * 1099511627776 = (749132627591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P04LogArgument / pow2z q11EdgeS002G018082P04LogK)) = q11EdgeS002G018082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P04LogY_exact : logCoordinate q11EdgeS002G018082P04LogDown = q11EdgeS002G018082P04LogY := by
  have hBridge1 : q11EdgeS002G018082P04LogDown = N3.frac (374566313795) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374566313795 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175189500093 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P04LogDown - (1 : Rat)) = N3.frac (-175189500093) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374566313795 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924322127683 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P04LogDown + (1 : Rat)) = N3.frac (924322127683) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175189500093 : Int) * 549755813888 * (924322127683 : Int) = (-175189500093 : Int) * 549755813888 * (924322127683 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P04LogDown - (1 : Rat)) / (q11EdgeS002G018082P04LogDown + (1 : Rat))) = N3.frac (-175189500093) (924322127683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P04LogDown = ((q11EdgeS002G018082P04LogDown - (1 : Rat)) / (q11EdgeS002G018082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P04LogDown = N3.frac (-175189500093) (924322127683) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt23 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175189500093 : Int) * 924322127683 = (-175189500093 : Int) * 924322127683 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P04LogDown = q11EdgeS002G018082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P04LogH0 : Rat := ((177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028 : Rat) / 175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865)
def q11EdgeS002G018082P04LogH1 : Rat := ((209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161 : Rat) / 615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355)
def q11EdgeS002G018082P04LogH2 : Rat := ((49288571770794485602007899646617245615448931316759901797397369847104685408 : Rat) / 240104792609457331817617029863704296921081158392328598448348822186115855065)
def q11EdgeS002G018082P04LogH3 : Rat := ((8260391262961817622099748640677745051430865191271 : Rat) / 56206187101072270736784275490631413046604740500317)
def q11EdgeS002G018082P04LogH4 : Rat := ((9674307601454226927511220 : Rat) / 84582768176718387339900411)
def q11EdgeS002G018082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P04LogP1 : Rat := ((30691360942835247008649 : Rat) / 854371395724428154948489)
def q11EdgeS002G018082P04LogP2 : Rat := ((941959636523392862201042147140173102680805201 : Rat) / 729950481832107412166029551826381987618243383121)
def q11EdgeS002G018082P04LogP3 : Rat := ((28910023198121345328952916320699384478185821933192051008805931183449 : Rat) / 623648811972616446279524752892738433561249762057996359606100836847054169)
def q11EdgeS002G018082P04LogP4 : Rat := ((887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401 : Rat) / 532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641)
def q11EdgeS002G018082P04LogP5 : Rat := ((27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249 : Rat) / 455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449)
def q11EdgeS002G018082P04LogP6 : Rat := ((835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601 : Rat) / 388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561)
theorem q11EdgeS002G018082P04LogH6_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 6 0 = q11EdgeS002G018082P04LogH6 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P04LogH5_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 5 1 = q11EdgeS002G018082P04LogH5 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30691360942835247008649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 854371395724428154948489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH6)) = q11EdgeS002G018082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 5 0 q11EdgeS002G018082P04LogH6 q11EdgeS002G018082P04LogH5 q11EdgeS002G018082P04LogH6_exact hBridge32
theorem q11EdgeS002G018082P04LogH4_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 4 2 = q11EdgeS002G018082P04LogH4 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH4 = N3.frac (9674307601454226927511220) (84582768176718387339900411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9398085352968709704433379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30691360942835247008649 : Int) * (1 : Int) * (9398085352968709704433379 : Int) = (30691360942835247008649 : Int) * 854371395724428154948489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH5) = N3.frac (30691360942835247008649) (9398085352968709704433379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9398085352968709704433379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84582768176718387339900411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9398085352968709704433379 + (30691360942835247008649 : Int) * 9) * (84582768176718387339900411 : Int) = (9674307601454226927511220 : Int) * 9 * 9398085352968709704433379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH5)) = N3.frac (9674307601454226927511220) (84582768176718387339900411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84582768176718387339900411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84582768176718387339900411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9674307601454226927511220 : Int) * 84582768176718387339900411 = (9674307601454226927511220 : Int) * 84582768176718387339900411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH5)) = q11EdgeS002G018082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 4 1 q11EdgeS002G018082P04LogH5 q11EdgeS002G018082P04LogH4 q11EdgeS002G018082P04LogH5_exact hBridge32
theorem q11EdgeS002G018082P04LogH3_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 3 3 = q11EdgeS002G018082P04LogH3 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH3 = N3.frac (8260391262961817622099748640677745051430865191271) (56206187101072270736784275490631413046604740500317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P04LogH4 = N3.frac (9674307601454226927511220) (84582768176718387339900411) := rfl
  have hInt19 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84582768176718387339900411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8029455300153181533826325070090201863800677214331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30691360942835247008649 : Int) * (9674307601454226927511220 : Int) * (8029455300153181533826325070090201863800677214331 : Int) = (32990851829805155467631938655363312518598282420 : Int) * 854371395724428154948489 * 84582768176718387339900411 := rfl
  have hBridge23 : ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH4) = N3.frac (32990851829805155467631938655363312518598282420) (8029455300153181533826325070090201863800677214331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8029455300153181533826325070090201863800677214331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56206187101072270736784275490631413046604740500317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8029455300153181533826325070090201863800677214331 + (32990851829805155467631938655363312518598282420 : Int) * 7) * (56206187101072270736784275490631413046604740500317 : Int) = (8260391262961817622099748640677745051430865191271 : Int) * 7 * 8029455300153181533826325070090201863800677214331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH4)) = N3.frac (8260391262961817622099748640677745051430865191271) (56206187101072270736784275490631413046604740500317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56206187101072270736784275490631413046604740500317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56206187101072270736784275490631413046604740500317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8260391262961817622099748640677745051430865191271 : Int) * 56206187101072270736784275490631413046604740500317 = (8260391262961817622099748640677745051430865191271 : Int) * 56206187101072270736784275490631413046604740500317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH4)) = q11EdgeS002G018082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 3 2 q11EdgeS002G018082P04LogH4 q11EdgeS002G018082P04LogH3 q11EdgeS002G018082P04LogH4_exact hBridge32
theorem q11EdgeS002G018082P04LogH2_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 2 4 = q11EdgeS002G018082P04LogH2 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH2 = N3.frac (49288571770794485602007899646617245615448931316759901797397369847104685408) (240104792609457331817617029863704296921081158392328598448348822186115855065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P04LogH3 = N3.frac (8260391262961817622099748640677745051430865191271) (56206187101072270736784275490631413046604740500317) := rfl
  have hInt19 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56206187101072270736784275490631413046604740500317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48020958521891466363523405972740859384216231678465719689669764437223171013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30691360942835247008649 : Int) * (8260391262961817622099748640677745051430865191271 : Int) * (48020958521891466363523405972740859384216231678465719689669764437223171013 : Int) = (253522649780603847696898734775277246246539927658836421545521081976302879 : Int) * 854371395724428154948489 * 56206187101072270736784275490631413046604740500317 := rfl
  have hBridge23 : ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH3) = N3.frac (253522649780603847696898734775277246246539927658836421545521081976302879) (48020958521891466363523405972740859384216231678465719689669764437223171013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48020958521891466363523405972740859384216231678465719689669764437223171013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240104792609457331817617029863704296921081158392328598448348822186115855065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48020958521891466363523405972740859384216231678465719689669764437223171013 + (253522649780603847696898734775277246246539927658836421545521081976302879 : Int) * 5) * (240104792609457331817617029863704296921081158392328598448348822186115855065 : Int) = (49288571770794485602007899646617245615448931316759901797397369847104685408 : Int) * 5 * 48020958521891466363523405972740859384216231678465719689669764437223171013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH3)) = N3.frac (49288571770794485602007899646617245615448931316759901797397369847104685408) (240104792609457331817617029863704296921081158392328598448348822186115855065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240104792609457331817617029863704296921081158392328598448348822186115855065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240104792609457331817617029863704296921081158392328598448348822186115855065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49288571770794485602007899646617245615448931316759901797397369847104685408 : Int) * 240104792609457331817617029863704296921081158392328598448348822186115855065 = (49288571770794485602007899646617245615448931316759901797397369847104685408 : Int) * 240104792609457331817617029863704296921081158392328598448348822186115855065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH3)) = q11EdgeS002G018082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 2 3 q11EdgeS002G018082P04LogH3 q11EdgeS002G018082P04LogH2 q11EdgeS002G018082P04LogH3_exact hBridge32
theorem q11EdgeS002G018082P04LogH1_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 1 5 = q11EdgeS002G018082P04LogH1 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH1 = N3.frac (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161) (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P04LogH2 = N3.frac (49288571770794485602007899646617245615448931316759901797397369847104685408) (240104792609457331817617029863704296921081158392328598448348822186115855065) := rfl
  have hInt19 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240104792609457331817617029863704296921081158392328598448348822186115855065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205138666781866422682354119848163044849444248662671474095426179835484714341539944996356341264746785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30691360942835247008649 : Int) * (49288571770794485602007899646617245615448931316759901797397369847104685408 : Int) * (205138666781866422682354119848163044849444248662671474095426179835484714341539944996356341264746785 : Int) = (1512733346574293783846584246950865932633514521003004910879944798834184405134663033316584200093792 : Int) * 854371395724428154948489 * 240104792609457331817617029863704296921081158392328598448348822186115855065 := rfl
  have hBridge23 : ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH2) = N3.frac (1512733346574293783846584246950865932633514521003004910879944798834184405134663033316584200093792) (205138666781866422682354119848163044849444248662671474095426179835484714341539944996356341264746785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205138666781866422682354119848163044849444248662671474095426179835484714341539944996356341264746785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205138666781866422682354119848163044849444248662671474095426179835484714341539944996356341264746785 + (1512733346574293783846584246950865932633514521003004910879944798834184405134663033316584200093792 : Int) * 3) * (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 : Int) = (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161 : Int) * 3 * 205138666781866422682354119848163044849444248662671474095426179835484714341539944996356341264746785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH2)) = N3.frac (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161) (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161 : Int) * 615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 = (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161 : Int) * 615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH2)) = q11EdgeS002G018082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 1 4 q11EdgeS002G018082P04LogH2 q11EdgeS002G018082P04LogH1 q11EdgeS002G018082P04LogH2_exact hBridge32
theorem q11EdgeS002G018082P04LogH0_exact : hsum (q11EdgeS002G018082P04LogY ^ 2) 0 6 = q11EdgeS002G018082P04LogH0 := by
  have hBridge1 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt2 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge6 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge8 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P04LogH0 = N3.frac (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028) (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P04LogH1 = N3.frac (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161) (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355) := rfl
  have hInt19 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30691360942835247008649 : Int) * (209676866821589304033893872589015642647344792225680488828066014231987267556943934096306093865028161 : Int) * (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) = (2145089466994731207995480222639320919653751029539672831039393560603105450867220148721594514315952194075640748076465188163 : Int) * 854371395724428154948489 * 615416000345599268047062359544489134548332745988014422286278539506454143024619834989069023794240355 := rfl
  have hBridge23 : ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH1) = N3.frac (2145089466994731207995480222639320919653751029539672831039393560603105450867220148721594514315952194075640748076465188163) (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 + (2145089466994731207995480222639320919653751029539672831039393560603105450867220148721594514315952194075640748076465188163 : Int) * 1) * (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) = (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028 : Int) * 1 * 175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH1)) = N3.frac (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028) (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028 : Int) * 175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 = (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028 : Int) * 175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P04LogY ^ 2) * q11EdgeS002G018082P04LogH1)) = q11EdgeS002G018082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 0 5 q11EdgeS002G018082P04LogH1 q11EdgeS002G018082P04LogH0 q11EdgeS002G018082P04LogH1_exact hBridge32
theorem q11EdgeS002G018082P04LogP0_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P04LogP0 := by
  have hBridge1 : q11EdgeS002G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P04LogP1_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P04LogP1 := by
  have hBridge1 : q11EdgeS002G018082P04LogP1 = N3.frac (30691360942835247008649) (854371395724428154948489) := rfl
  have hBridge2 : q11EdgeS002G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt4 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge8 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge10 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30691360942835247008649 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 1 * 854371395724428154948489 := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogP0 * (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30691360942835247008649 : Int) * 854371395724428154948489 = (30691360942835247008649 : Int) * 854371395724428154948489 := rfl
  have hBridge19 : (q11EdgeS002G018082P04LogP0 * (q11EdgeS002G018082P04LogY ^ 2)) = q11EdgeS002G018082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 0 q11EdgeS002G018082P04LogP0 q11EdgeS002G018082P04LogP1 q11EdgeS002G018082P04LogP0_exact hBridge19
theorem q11EdgeS002G018082P04LogP2_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P04LogP2 := by
  have hBridge1 : q11EdgeS002G018082P04LogP2 = N3.frac (941959636523392862201042147140173102680805201) (729950481832107412166029551826381987618243383121) := rfl
  have hBridge2 : q11EdgeS002G018082P04LogP1 = N3.frac (30691360942835247008649) (854371395724428154948489) := rfl
  have hBridge3 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt4 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge8 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge10 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge9.trans hBridge8
  have hInt11 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729950481832107412166029551826381987618243383121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30691360942835247008649 : Int) * (30691360942835247008649 : Int) * (729950481832107412166029551826381987618243383121 : Int) = (941959636523392862201042147140173102680805201 : Int) * 854371395724428154948489 * 854371395724428154948489 := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogP1 * (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (941959636523392862201042147140173102680805201) (729950481832107412166029551826381987618243383121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729950481832107412166029551826381987618243383121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729950481832107412166029551826381987618243383121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (941959636523392862201042147140173102680805201 : Int) * 729950481832107412166029551826381987618243383121 = (941959636523392862201042147140173102680805201 : Int) * 729950481832107412166029551826381987618243383121 := rfl
  have hBridge19 : (q11EdgeS002G018082P04LogP1 * (q11EdgeS002G018082P04LogY ^ 2)) = q11EdgeS002G018082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 1 q11EdgeS002G018082P04LogP1 q11EdgeS002G018082P04LogP2 q11EdgeS002G018082P04LogP1_exact hBridge19
theorem q11EdgeS002G018082P04LogP3_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P04LogP3 := by
  have hBridge1 : q11EdgeS002G018082P04LogP3 = N3.frac (28910023198121345328952916320699384478185821933192051008805931183449) (623648811972616446279524752892738433561249762057996359606100836847054169) := rfl
  have hBridge2 : q11EdgeS002G018082P04LogP2 = N3.frac (941959636523392862201042147140173102680805201) (729950481832107412166029551826381987618243383121) := rfl
  have hBridge3 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt4 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge8 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge10 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge9.trans hBridge8
  have hInt11 : (729950481832107412166029551826381987618243383121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623648811972616446279524752892738433561249762057996359606100836847054169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (941959636523392862201042147140173102680805201 : Int) * (30691360942835247008649 : Int) * (623648811972616446279524752892738433561249762057996359606100836847054169 : Int) = (28910023198121345328952916320699384478185821933192051008805931183449 : Int) * 729950481832107412166029551826381987618243383121 * 854371395724428154948489 := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogP2 * (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (28910023198121345328952916320699384478185821933192051008805931183449) (623648811972616446279524752892738433561249762057996359606100836847054169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623648811972616446279524752892738433561249762057996359606100836847054169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623648811972616446279524752892738433561249762057996359606100836847054169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28910023198121345328952916320699384478185821933192051008805931183449 : Int) * 623648811972616446279524752892738433561249762057996359606100836847054169 = (28910023198121345328952916320699384478185821933192051008805931183449 : Int) * 623648811972616446279524752892738433561249762057996359606100836847054169 := rfl
  have hBridge19 : (q11EdgeS002G018082P04LogP2 * (q11EdgeS002G018082P04LogY ^ 2)) = q11EdgeS002G018082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 2 q11EdgeS002G018082P04LogP2 q11EdgeS002G018082P04LogP3 q11EdgeS002G018082P04LogP2_exact hBridge19
theorem q11EdgeS002G018082P04LogP4_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P04LogP4 := by
  have hBridge1 : q11EdgeS002G018082P04LogP4 = N3.frac (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401) (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641) := rfl
  have hBridge2 : q11EdgeS002G018082P04LogP3 = N3.frac (28910023198121345328952916320699384478185821933192051008805931183449) (623648811972616446279524752892738433561249762057996359606100836847054169) := rfl
  have hBridge3 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt4 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge8 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge10 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge9.trans hBridge8
  have hInt11 : (623648811972616446279524752892738433561249762057996359606100836847054169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28910023198121345328952916320699384478185821933192051008805931183449 : Int) * (30691360942835247008649 : Int) * (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 : Int) = (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401 : Int) * 623648811972616446279524752892738433561249762057996359606100836847054169 * 854371395724428154948489 := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogP3 * (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401) (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401 : Int) * 532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 = (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401 : Int) * 532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 := rfl
  have hBridge19 : (q11EdgeS002G018082P04LogP3 * (q11EdgeS002G018082P04LogY ^ 2)) = q11EdgeS002G018082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 3 q11EdgeS002G018082P04LogP3 q11EdgeS002G018082P04LogP4 q11EdgeS002G018082P04LogP3_exact hBridge19
theorem q11EdgeS002G018082P04LogP5_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P04LogP5 := by
  have hBridge1 : q11EdgeS002G018082P04LogP5 = N3.frac (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249) (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449) := rfl
  have hBridge2 : q11EdgeS002G018082P04LogP4 = N3.frac (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401) (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641) := rfl
  have hBridge3 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt4 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge8 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge10 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge9.trans hBridge8
  have hInt11 : (532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (887287956839282396201723727684630887145462358343517697280600089310776652227302725708650401 : Int) * (30691360942835247008649 : Int) * (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 : Int) = (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249 : Int) * 532827705926925773200919791813410506102452593929016815832275791780479777510493363626899587700641 * 854371395724428154948489 := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogP4 * (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249) (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249 : Int) * 455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 = (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249 : Int) * 455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 := rfl
  have hBridge19 : (q11EdgeS002G018082P04LogP4 * (q11EdgeS002G018082P04LogY ^ 2)) = q11EdgeS002G018082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 4 q11EdgeS002G018082P04LogP4 q11EdgeS002G018082P04LogP5 q11EdgeS002G018082P04LogP4_exact hBridge19
theorem q11EdgeS002G018082P04LogP6_exact : (q11EdgeS002G018082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P04LogP6 := by
  have hBridge1 : q11EdgeS002G018082P04LogP6 = N3.frac (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601) (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561) := rfl
  have hBridge2 : q11EdgeS002G018082P04LogP5 = N3.frac (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249) (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449) := rfl
  have hBridge3 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hInt4 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge8 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge10 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge9.trans hBridge8
  have hInt11 : (455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27232074943585238117854046411217979086549166712735405414544041258808096190431024620716417373637952138138164318249 : Int) * (30691360942835247008649 : Int) * (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 : Int) = (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601 : Int) * 455232750793432732821202372556622009389428933393818012936197971539690797371290614146489367001357446598645827285307281449 * 854371395724428154948489 := rfl
  have hBridge15 : (q11EdgeS002G018082P04LogP5 * (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601) (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601 : Int) * 388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 = (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601 : Int) * 388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 := rfl
  have hBridge19 : (q11EdgeS002G018082P04LogP5 * (q11EdgeS002G018082P04LogY ^ 2)) = q11EdgeS002G018082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04LogY ^ 2) 5 q11EdgeS002G018082P04LogP5 q11EdgeS002G018082P04LogP6 q11EdgeS002G018082P04LogP5_exact hBridge19
def q11EdgeS002G018082P04LogPositive : QI := ⟨((1102358280547 : Rat) / 1099511627776), ((137794785301 : Rat) / 137438953472)⟩
theorem q11EdgeS002G018082P04LogPositive_exact : logPos q11EdgeS002G018082P04LogArgument q11EdgeS002G018082P04LogK = q11EdgeS002G018082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P04LogArgument q11EdgeS002G018082P04LogK q11EdgeS002G018082P04LogDown q11EdgeS002G018082P04LogUp q11EdgeS002G018082P04LogY q11EdgeS002G018082P04LogH0 q11EdgeS002G018082P04LogP6 q11EdgeS002G018082P04LogPositive
    q11EdgeS002G018082P04LogDown_exact q11EdgeS002G018082P04LogUp_exact q11EdgeS002G018082P04LogY_exact q11EdgeS002G018082P04LogH0_exact q11EdgeS002G018082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04LogDown = N3.frac (374566313795) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082P04LogUp = N3.frac (749132627591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P04LogY = N3.frac (-175189500093) (924322127683) := rfl
  have hBridge7 : q11EdgeS002G018082P04LogH0 = N3.frac (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028) (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865) := rfl
  have hBridge8 : q11EdgeS002G018082P04LogP6 = N3.frac (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601) (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374566313795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374566313794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924322127683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924322127682 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175189500093 : Int) * 1 < (0 : Int) * 924322127683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175189500092 rfl
  have hBridge16 : q11EdgeS002G018082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082P04LogY) = N3.frac (175189500093) (924322127683) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175189500093) (924322127683))
  have hInt18 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175189500093 : Int) * (177409698522466333344158393656938794534583890386159607811475612603384062438814106595120000809838569134554284252919768546028 : Int) * (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) = (-31080316395800717667985805906569009555211792356522410418601350360647784178739341734155487295221374082712984710640436227215910780780604 : Int) * 924322127683 * 175264609055471602136162913434299473614930139356619934980436219042780956987946886446398406295522616940478643504843303357865 := rfl
  have hBridge22 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0) = N3.frac (-31080316395800717667985805906569009555211792356522410418601350360647784178739341734155487295221374082712984710640436227215910780780604) (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31080316395800717667985805906569009555211792356522410418601350360647784178739341734155487295221374082712984710640436227215910780780604 : Int) * (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) = (-62160632791601435335971611813138019110423584713044820837202700721295568357478683468310974590442748165425969421280872454431821561561208 : Int) * 1 * 162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) = N3.frac (-62160632791601435335971611813138019110423584713044820837202700721295568357478683468310974590442748165425969421280872454431821561561208) (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359503852429014468406110789144331072871067604144696206855043286864104839583828305233410113663030823808304799447953458572518618095425338347089608269724870163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175189500093 : Int) * (835789441315914339754010228451202717169238163598621188689348158694149505152060841955496382211859522107974317430803551805639505691535601 : Int) * (359503852429014468406110789144331072871067604144696206855043286864104839583828305233410113663030823808304799447953458572518618095425338347089608269724870163 : Int) = (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * 924322127683 * 388937840674855902508524723146661928782212855958650902484870104669622993991656114856924751749182369582734484320038143782240718653871333220280561 := rfl
  have hBridge32 : ((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) = N3.frac (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893) (359503852429014468406110789144331072871067604144696206855043286864104839583828305233410113663030823808304799447953458572518618095425338347089608269724870163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924322127683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175189500093 : Int) * (-175189500093 : Int) * (854371395724428154948489 : Int) = (30691360942835247008649 : Int) * 924322127683 * 924322127683 := rfl
  have hBridge37 : (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) = N3.frac (30691360942835247008649) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082P04LogY ^ 2) = (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogY) := pow_two q11EdgeS002G018082P04LogY
  have hBridge39 : (q11EdgeS002G018082P04LogY ^ 2) = N3.frac (30691360942835247008649) (854371395724428154948489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 854371395724428154948489 - (30691360942835247008649 : Int) * 1) * (854371395724428154948489 : Int) = (823680034781592907939840 : Int) * 1 * 854371395724428154948489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2)) = N3.frac (823680034781592907939840) (854371395724428154948489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (359503852429014468406110789144331072871067604144696206855043286864104839583828305233410113663030823808304799447953458572518618095425338347089608269724870163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (854371395724428154948489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (346589489248721976626821599438749489255009820505316577448877225804827123922175032388351175718886614321131241376890924660205749988580327532346520819235553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (823680034781592907939840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * 854371395724428154948489 * (346589489248721976626821599438749489255009820505316577448877225804827123922175032388351175718886614321131241376890924660205749988580327532346520819235553280 : Int) = (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * 359503852429014468406110789144331072871067604144696206855043286864104839583828305233410113663030823808304799447953458572518618095425338347089608269724870163 * (823680034781592907939840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))) = N3.frac (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893) (346589489248721976626821599438749489255009820505316577448877225804827123922175032388351175718886614321131241376890924660205749988580327532346520819235553280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (346589489248721976626821599438749489255009820505316577448877225804827123922175032388351175718886614321131241376890924660205749988580327532346520819235553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * (173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 : Int) = (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * 1 * 346589489248721976626821599438749489255009820505316577448877225804827123922175032388351175718886614321131241376890924660205749988580327532346520819235553280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2)))) = N3.frac (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893) (173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G018082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G018082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749132627591 : Int) * 549755813888 - (374566313795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G018082P04LogUp - q11EdgeS002G018082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749132627590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374566313795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (749132627590 : Int) = (1 : Int) * 1099511627776 * (374566313795 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082P04LogUp - q11EdgeS002G018082P04LogDown) / q11EdgeS002G018082P04LogDown) = N3.frac (1) (749132627590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62160632791601435335971611813138019110423584713044820837202700721295568357478683468310974590442748165425969421280872454431821561561208 : Int) * 173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 - (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * 162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795) * (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) = (-5120047229257667640845018960912430251630068864846101623672583607309456923203907676646753531604795241504777844857868684036276927785236213890942685011012111433 : Int) * 162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 * 173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) = N3.frac (-5120047229257667640845018960912430251630068864846101623672583607309456923203907676646753531604795241504777844857868684036276927785236213890942685011012111433) (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5120047229257667640845018960912430251630068864846101623672583607309456923203907676646753531604795241504777844857868684036276927785236213890942685011012111433 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280) * (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 : Int) = (1275848614849662041924393305576022460827397704397863563169674085150888913881452698272603682812421101322879296016410106479505672903987058101617453689469235710151354286366727 : Int) * 13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogK : Rat) * L2.lo)) = N3.frac (1275848614849662041924393305576022460827397704397863563169674085150888913881452698272603682812421101322879296016410106479505672903987058101617453689469235710151354286366727) (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62160632791601435335971611813138019110423584713044820837202700721295568357478683468310974590442748165425969421280872454431821561561208 : Int) * 173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 + (146421534407142793266715208514374929665482101958499795950564329795658083491392866850904091753365727294037902239585370360118812500271750200702310893 : Int) * 162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795) * (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) = (-5120047206708751342145028797838288140416329696361857922063615030922550134672562818972252036565565111486455841576031739140129892326939088849093154102856233911 : Int) * 162000956349682700259482952023107834082359145845514635012289924965099135764413973065930169839377767366871399532818410475255995172276795 * 173294744624360988313410799719374744627504910252658288724438612902413561961087516194175587859443307160565620688445462330102874994290163766173260409617776640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) = N3.frac (-5120047206708751342145028797838288140416329696361857922063615030922550134672562818972252036565565111486455841576031739140129892326939088849093154102856233911) (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749132627590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5120047206708751342145028797838288140416329696361857922063615030922550134672562818972252036565565111486455841576031739140129892326939088849093154102856233911 : Int) * 749132627590 + (1 : Int) * 13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280) * (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) = (-5120047206690939148623297962955947020600424795660030678494130752505470792956200713896897874007521081245691602629978396552451050683472123946875868461008008119 : Int) * 13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 * 749132627590 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogUp - q11EdgeS002G018082P04LogDown) / q11EdgeS002G018082P04LogDown)) = N3.frac (-5120047206690939148623297962955947020600424795660030678494130752505470792956200713896897874007521081245691602629978396552451050683472123946875868461008008119) (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5120047206690939148623297962955947020600424795660030678494130752505470792956200713896897874007521081245691602629978396552451050683472123946875868461008008119 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280) * (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 : Int) = (1275848617001792978761437867785021600921192463417987488936722788438289684708867259461952604220052177921331795669105243196973265399694063711406601953317043454558119471063033 : Int) * 13343695336075796100132631578391855336317878089454688231781773193485844271003738746951520265177134651363552793010300599417921374560342609995341051540568801280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogUp - q11EdgeS002G018082P04LogDown) / q11EdgeS002G018082P04LogDown)) + ((q11EdgeS002G018082P04LogK : Rat) * L2.hi)) = N3.frac (1275848617001792978761437867785021600921192463417987488936722788438289684708867259461952604220052177921331795669105243196973265399694063711406601953317043454558119471063033) (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102358280547 : Int) * 1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 ≤ (1275848614849662041924393305576022460827397704397863563169674085150888913881452698272603682812421101322879296016410106479505672903987058101617453689469235710151354286366727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1030140191889849067511244969466557436974974912713935891637195426640653808979616803146639932584258614816867981266805193142917093957544676499976880660326878733954848655409152 rfl
  have hInt115 : (1275848614849662041924393305576022460827397704397863563169674085150888913881452698272603682812421101322879296016410106479505672903987058101617453689469235710151354286366727 : Int) * 1099511627776 < ((1102358280547 : Int)+1) * 1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242413760906686052511779740081616022680584444877186566990674483931955546088946538657055771415941146703856581665237939583553984396369833272833201922201121266045151344590847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogK : Rat) * L2.lo))) = N3.frac (1102358280547) 1099511627776 := root129_rdn_cert (1102358280547 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102358282408 : Int)-1) * 1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 < (1275848617001792978761437867785021600921192463417987488936722788438289684708867259461952604220052177921331795669105243196973265399694063711406601953317043454558119471063033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372777539121233276151224050176463284708686154597271978799225646114971920317588178806968751060551202020085365368236359389363385662586386797130703340028226425995542929604607 rfl
  have hInt119 : (1275848617001792978761437867785021600921192463417987488936722788438289684708867259461952604220052177921331795669105243196973265399694063711406601953317043454558119471063033 : Int) * 1099511627776 ≤ (1102358282408 : Int) * 1272553952796535120023024709548173459655559357591122458627869910572609355068563341803695704000199761520724562932043132726471078353914509772810082582528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899776413675301843871800659371710174946873202993850479828644264457637434750975162996726952939648559500639197563806773337107692691328122975679379242499773574004457070395392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogUp - q11EdgeS002G018082P04LogDown) / q11EdgeS002G018082P04LogDown)) + ((q11EdgeS002G018082P04LogK : Rat) * L2.hi))) = N3.frac (1102358282408) 1099511627776 := root129_rup_cert (1102358282408 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082P04LogPositive.lo = N3.frac (1102358280547) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G018082P04LogPositive.hi = N3.frac (137794785301) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102358280547 : Int) * 1099511627776 = (1102358280547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogK : Rat) * L2.lo))) = q11EdgeS002G018082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102358282408 : Int) * 137438953472 = (137794785301 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082P04LogY * q11EdgeS002G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P04LogY) * q11EdgeS002G018082P04LogP6) / ((1 : Rat) - (q11EdgeS002G018082P04LogY ^ 2))))) + ((q11EdgeS002G018082P04LogUp - q11EdgeS002G018082P04LogDown) / q11EdgeS002G018082P04LogDown)) + ((q11EdgeS002G018082P04LogK : Rat) * L2.hi))) = q11EdgeS002G018082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082P04LogValue : QI := ⟨((1102358280547 : Rat) / 1099511627776), ((137794785301 : Rat) / 137438953472)⟩
theorem q11EdgeS002G018082P04LogValue_exact : logI q11EdgeS002G018082P04LogArgument = q11EdgeS002G018082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P04LogArgument q11EdgeS002G018082P04LogK q11EdgeS002G018082P04LogPositive q11EdgeS002G018082P04LogValue q11EdgeS002G018082P04LogK_exact q11EdgeS002G018082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04LogArgument = N3.frac (16825237593695175450078849574633264190041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (16825237593695175450078849574633264190041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16825237593695175450078849574633264190040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P04LogPositive.lo = N3.frac (1102358280547) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082P04LogPositive.hi = N3.frac (137794785301) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G018082P04LogValue.lo = N3.frac (1102358280547) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082P04LogValue.hi = N3.frac (137794785301) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1102358280547 : Int) * 1099511627776 = (1102358280547 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082P04LogPositive.lo = q11EdgeS002G018082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137794785301 : Int) * 137438953472 = (137794785301 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G018082P04LogPositive.hi = q11EdgeS002G018082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P04AtanMagnitude : Rat := ((129003314001589492571 : Rat) / 13541882081250000000)
def q11EdgeS002G018082P04AtanReduced : Rat := ((13541882081250000000 : Rat) / 129003314001589492571)
def q11EdgeS002G018082P04AtanRatio : Rat := ((13541882081250000000 : Rat) / 129003314001589492571)
def q11EdgeS002G018082P04AtanDown : Rat := ((115419180705 : Rat) / 1099511627776)
def q11EdgeS002G018082P04AtanUp : Rat := ((57709590353 : Rat) / 549755813888)
def q11EdgeS002G018082P04AtanIndex : Nat := 0
theorem q11EdgeS002G018082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P04AtanArgument = q11EdgeS002G018082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P04AtanArgument = N3.frac (129003314001589492571) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (129003314001589492571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129003314001589492571 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P04AtanMagnitude = N3.frac (129003314001589492571) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129003314001589492571 : Int) * 13541882081250000000 = (129003314001589492571 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082P04AtanArgument = q11EdgeS002G018082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P04AtanMagnitude = q11EdgeS002G018082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P04AtanMagnitude = N3.frac (129003314001589492571) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (129003314001589492571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115461431920339492570 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (129003314001589492571 : Int) = (13541882081250000000 : Int) * 1 * (129003314001589492571 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P04AtanMagnitude) = N3.frac (13541882081250000000) (129003314001589492571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P04AtanReduced = N3.frac (13541882081250000000) (129003314001589492571) := rfl
  have hInt14 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 129003314001589492571 = (13541882081250000000 : Int) * 129003314001589492571 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P04AtanMagnitude) = q11EdgeS002G018082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P04AtanIndex_exact : atIdx q11EdgeS002G018082P04AtanReduced = q11EdgeS002G018082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P04AtanReduced = N3.frac (13541882081250000000) (129003314001589492571) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129003314001589492571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129003314001589492570 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13541882081250000000 : Int) * 8 < (1 : Int) * 129003314001589492571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20668257351589492570 rfl
  have hBridge13 : q11EdgeS002G018082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P04AtanIndex]
theorem q11EdgeS002G018082P04AtanRatio_exact : (q11EdgeS002G018082P04AtanReduced - (q11EdgeS002G018082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P04AtanReduced * ((q11EdgeS002G018082P04AtanIndex : Rat) / 4)) = q11EdgeS002G018082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P04AtanReduced = N3.frac (13541882081250000000) (129003314001589492571) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 1 - (0 : Int) * 129003314001589492571) * (129003314001589492571 : Int) = (13541882081250000000 : Int) * 129003314001589492571 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P04AtanReduced - ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (13541882081250000000) (129003314001589492571) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129003314001589492571 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P04AtanReduced * ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P04AtanReduced * ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13541882081250000000 : Int) * 1 * (129003314001589492571 : Int) = (13541882081250000000 : Int) * 129003314001589492571 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P04AtanReduced - ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P04AtanReduced * ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13541882081250000000) (129003314001589492571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P04AtanRatio = N3.frac (13541882081250000000) (129003314001589492571) := rfl
  have hInt35 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129003314001589492571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13541882081250000000 : Int) * 129003314001589492571 = (13541882081250000000 : Int) * 129003314001589492571 := rfl
  have hBridge38 : ((q11EdgeS002G018082P04AtanReduced - ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P04AtanReduced * ((q11EdgeS002G018082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P04AtanDown_exact : rdn q11EdgeS002G018082P04AtanRatio = q11EdgeS002G018082P04AtanDown := by
  have hBridge1 : q11EdgeS002G018082P04AtanRatio = N3.frac (13541882081250000000) (129003314001589492571) := rfl
  have hInt2 : 0 < (129003314001589492571 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115419180705 : Int) * 129003314001589492571 ≤ (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12519888518495957445 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 < ((115419180705 : Int)+1) * 129003314001589492571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116483425483093535125 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P04AtanRatio) = N3.frac (115419180705) 1099511627776 := root129_rdn_cert (115419180705 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115419180705 : Int) * 1099511627776 = (115419180705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P04AtanRatio) = q11EdgeS002G018082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P04AtanUp_exact : rup q11EdgeS002G018082P04AtanRatio = q11EdgeS002G018082P04AtanUp := by
  have hBridge1 : q11EdgeS002G018082P04AtanRatio = N3.frac (13541882081250000000) (129003314001589492571) := rfl
  have hInt2 : 0 < (129003314001589492571 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115419180706 : Int)-1) * 129003314001589492571 < (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12519888518495957444 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 ≤ (115419180706 : Int) * 129003314001589492571 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116483425483093535126 rfl
  have hBridge5 : (rup q11EdgeS002G018082P04AtanRatio) = N3.frac (115419180706) 1099511627776 := root129_rup_cert (115419180706 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P04AtanUp = N3.frac (57709590353) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115419180706 : Int) * 549755813888 = (57709590353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P04AtanRatio) = q11EdgeS002G018082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P04AtanH0 : Rat := ((198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G018082P04AtanH1 : Rat := ((163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G018082P04AtanH2 : Rat := ((134985495170006191096133019178505702563349253346565274865763421137930398877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G018082P04AtanH3 : Rat := ((15939974659817115859882167641014715642174898667911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G018082P04AtanH4 : Rat := ((13178289730289399923094711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G018082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P04AtanP1 : Rat := ((13321587274613444297025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G018082P04AtanP2 : Rat := ((177464687515142854557488546025252496423850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G018082P04AtanP3 : Rat := ((2364111322894978434044560418587237317562649371643801623096731890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G018082P04AtanP4 : Rat := ((31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G018082P04AtanP5 : Rat := ((419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G018082P04AtanP6 : Rat := ((5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G018082P04AtanH6_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 6 0 = q11EdgeS002G018082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P04AtanH5_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 5 1 = q11EdgeS002G018082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13321587274613444297025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH6)) = q11EdgeS002G018082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P04AtanDown ^ 2) 5 0 q11EdgeS002G018082P04AtanH6 q11EdgeS002G018082P04AtanH5 q11EdgeS002G018082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_acb298d1d8567b56 : q11EdgeS002G018082P04AtanH4 = N3.frac (13178289730289399923094711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanH4_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 4 2 = q11EdgeS002G018082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH4 = N3.frac (13178289730289399923094711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acb298d1d8567b56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13321587274613444297025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13321587274613444297025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH5) = N3.frac (-13321587274613444297025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13321587274613444297025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13178289730289399923094711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH5)) = N3.frac (13178289730289399923094711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13178289730289399923094711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13178289730289399923094711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH5)) = q11EdgeS002G018082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P04AtanDown ^ 2) 4 1 q11EdgeS002G018082P04AtanH5 q11EdgeS002G018082P04AtanH4 q11EdgeS002G018082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a4a9865fde9857c3 : q11EdgeS002G018082P04AtanH3 = N3.frac (15939974659817115859882167641014715642174898667911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanH3_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 3 3 = q11EdgeS002G018082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH3 = N3.frac (15939974659817115859882167641014715642174898667911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4a9865fde9857c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P04AtanH4 = N3.frac (13178289730289399923094711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acb298d1d8567b56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13321587274613444297025 : Int) * (13178289730289399923094711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19506192974688034336909359837771082005765614975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH4) = N3.frac (-19506192974688034336909359837771082005765614975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19506192974688034336909359837771082005765614975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15939974659817115859882167641014715642174898667911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH4)) = N3.frac (15939974659817115859882167641014715642174898667911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15939974659817115859882167641014715642174898667911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15939974659817115859882167641014715642174898667911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH4)) = q11EdgeS002G018082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P04AtanDown ^ 2) 3 2 q11EdgeS002G018082P04AtanH4 q11EdgeS002G018082P04AtanH3 q11EdgeS002G018082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_183127f1be7451cc : q11EdgeS002G018082P04AtanH2 = N3.frac (134985495170006191096133019178505702563349253346565274865763421137930398877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanH2_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 2 4 = q11EdgeS002G018082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH2 = N3.frac (134985495170006191096133019178505702563349253346565274865763421137930398877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_183127f1be7451cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P04AtanH3 = N3.frac (15939974659817115859882167641014715642174898667911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4a9865fde9857c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13321587274613444297025 : Int) * (15939974659817115859882167641014715642174898667911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-212345763585880456356177675739804631073401342571476981920051272320264775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH3) = N3.frac (-212345763585880456356177675739804631073401342571476981920051272320264775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-212345763585880456356177675739804631073401342571476981920051272320264775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134985495170006191096133019178505702563349253346565274865763421137930398877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH3)) = N3.frac (134985495170006191096133019178505702563349253346565274865763421137930398877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134985495170006191096133019178505702563349253346565274865763421137930398877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134985495170006191096133019178505702563349253346565274865763421137930398877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH3)) = q11EdgeS002G018082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P04AtanDown ^ 2) 2 3 q11EdgeS002G018082P04AtanH3 q11EdgeS002G018082P04AtanH2 q11EdgeS002G018082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dea3a26fe47d9590 : q11EdgeS002G018082P04AtanH1 = N3.frac (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanH1_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 1 5 = q11EdgeS002G018082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH1 = N3.frac (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dea3a26fe47d9590
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P04AtanH2 = N3.frac (134985495170006191096133019178505702563349253346565274865763421137930398877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_183127f1be7451cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13321587274613444297025 : Int) * (134985495170006191096133019178505702563349253346565274865763421137930398877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-359644210942829804800118743932288927150038373179586680102161682612812068699500766080095822888185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH2) = N3.frac (-359644210942829804800118743932288927150038373179586680102161682612812068699500766080095822888185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-359644210942829804800118743932288927150038373179586680102161682612812068699500766080095822888185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH2)) = N3.frac (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH2)) = q11EdgeS002G018082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P04AtanDown ^ 2) 1 4 q11EdgeS002G018082P04AtanH2 q11EdgeS002G018082P04AtanH1 q11EdgeS002G018082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1a643177339fda3 : q11EdgeS002G018082P04AtanH0 = N3.frac (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanH0_exact : hsum (-q11EdgeS002G018082P04AtanDown ^ 2) 0 6 = q11EdgeS002G018082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge8 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (-13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P04AtanH0 = N3.frac (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1a643177339fda3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P04AtanH1 = N3.frac (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dea3a26fe47d9590
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13321587274613444297025 : Int) * (163392069133081586930016315143258646042958133101923503245615718754472482679010820053527793225451797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-725547236312006604613144502563687717443726228511652678556835967125925265448174482681704043422529067267372737649562667975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH1) = N3.frac (-725547236312006604613144502563687717443726228511652678556835967125925265448174482681704043422529067267372737649562667975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-725547236312006604613144502563687717443726228511652678556835967125925265448174482681704043422529067267372737649562667975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH1)) = N3.frac (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P04AtanDown ^ 2)) * q11EdgeS002G018082P04AtanH1)) = q11EdgeS002G018082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P04AtanDown ^ 2) 0 5 q11EdgeS002G018082P04AtanH1 q11EdgeS002G018082P04AtanH0 q11EdgeS002G018082P04AtanH1_exact hBridge33
theorem q11EdgeS002G018082P04AtanP0_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_443add31656452f9 : q11EdgeS002G018082P04AtanP1 = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanP1_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP1 = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_443add31656452f9
  have hBridge2 : q11EdgeS002G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge10 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13321587274613444297025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04AtanP0 * (q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13321587274613444297025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13321587274613444297025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P04AtanP0 * (q11EdgeS002G018082P04AtanDown ^ 2)) = q11EdgeS002G018082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04AtanDown ^ 2) 0 q11EdgeS002G018082P04AtanP0 q11EdgeS002G018082P04AtanP1 q11EdgeS002G018082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d8b4b857c93d3b3e : q11EdgeS002G018082P04AtanP2 = N3.frac (177464687515142854557488546025252496423850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanP2_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP2 = N3.frac (177464687515142854557488546025252496423850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8b4b857c93d3b3e
  have hBridge2 : q11EdgeS002G018082P04AtanP1 = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_443add31656452f9
  have hBridge3 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge10 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13321587274613444297025 : Int) * (13321587274613444297025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (177464687515142854557488546025252496423850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04AtanP1 * (q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (177464687515142854557488546025252496423850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177464687515142854557488546025252496423850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (177464687515142854557488546025252496423850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P04AtanP1 * (q11EdgeS002G018082P04AtanDown ^ 2)) = q11EdgeS002G018082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04AtanDown ^ 2) 1 q11EdgeS002G018082P04AtanP1 q11EdgeS002G018082P04AtanP2 q11EdgeS002G018082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7631609d00cc772 : q11EdgeS002G018082P04AtanP3 = N3.frac (2364111322894978434044560418587237317562649371643801623096731890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanP3_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP3 = N3.frac (2364111322894978434044560418587237317562649371643801623096731890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7631609d00cc772
  have hBridge2 : q11EdgeS002G018082P04AtanP2 = N3.frac (177464687515142854557488546025252496423850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8b4b857c93d3b3e
  have hBridge3 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge10 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177464687515142854557488546025252496423850625 : Int) * (13321587274613444297025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2364111322894978434044560418587237317562649371643801623096731890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04AtanP2 * (q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (2364111322894978434044560418587237317562649371643801623096731890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2364111322894978434044560418587237317562649371643801623096731890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2364111322894978434044560418587237317562649371643801623096731890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P04AtanP2 * (q11EdgeS002G018082P04AtanDown ^ 2)) = q11EdgeS002G018082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04AtanDown ^ 2) 2 q11EdgeS002G018082P04AtanP2 q11EdgeS002G018082P04AtanP3 q11EdgeS002G018082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff06cf3912924132 : q11EdgeS002G018082P04AtanP4 = N3.frac (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanP4_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP4 = N3.frac (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff06cf3912924132
  have hBridge2 : q11EdgeS002G018082P04AtanP3 = N3.frac (2364111322894978434044560418587237317562649371643801623096731890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7631609d00cc772
  have hBridge3 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge10 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2364111322894978434044560418587237317562649371643801623096731890625 : Int) * (13321587274613444297025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04AtanP3 * (q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P04AtanP3 * (q11EdgeS002G018082P04AtanDown ^ 2)) = q11EdgeS002G018082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04AtanDown ^ 2) 3 q11EdgeS002G018082P04AtanP3 q11EdgeS002G018082P04AtanP4 q11EdgeS002G018082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2eee1e3c1cfb68e8 : q11EdgeS002G018082P04AtanP5 = N3.frac (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanP5_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP5 = N3.frac (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eee1e3c1cfb68e8
  have hBridge2 : q11EdgeS002G018082P04AtanP4 = N3.frac (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff06cf3912924132
  have hBridge3 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge10 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31493715314847300154034617254550854401965874106923230293410557880519088604469352312890625 : Int) * (13321587274613444297025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04AtanP4 * (q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P04AtanP4 * (q11EdgeS002G018082P04AtanDown ^ 2)) = q11EdgeS002G018082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04AtanDown ^ 2) 4 q11EdgeS002G018082P04AtanP4 q11EdgeS002G018082P04AtanP5 q11EdgeS002G018082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_debd729617dd3dac : q11EdgeS002G018082P04AtanP6 = N3.frac (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanP6_exact : (q11EdgeS002G018082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P04AtanP6 = N3.frac (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_debd729617dd3dac
  have hBridge2 : q11EdgeS002G018082P04AtanP5 = N3.frac (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eee1e3c1cfb68e8
  have hBridge3 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115419180705 : Int) * (115419180705 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13321587274613444297025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P04AtanDown ^ 2) = (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanDown) := pow_two q11EdgeS002G018082P04AtanDown
  have hBridge10 : (q11EdgeS002G018082P04AtanDown ^ 2) = N3.frac (13321587274613444297025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419546277168568337037267775561896420586288353445801702391230544611346927436105449545488606256644497298837890625 : Int) * (13321587274613444297025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P04AtanP5 * (q11EdgeS002G018082P04AtanDown ^ 2)) = N3.frac (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P04AtanP5 * (q11EdgeS002G018082P04AtanDown ^ 2)) = q11EdgeS002G018082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P04AtanDown ^ 2) 5 q11EdgeS002G018082P04AtanP5 q11EdgeS002G018082P04AtanP6 q11EdgeS002G018082P04AtanP5_exact hBridge19
def q11EdgeS002G018082P04AtanSeries : QI := ⟨((359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Rat) / (1001 * 2 ^ 520)), ((359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G018082P04AtanShifted : QI := ⟨((359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Rat) / (1001 * 2 ^ 520)), ((359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G018082P04AtanPositive : QI := ⟨((480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G018082P04AtanValue : QI := ⟨((1612110812815 : Rat) / 1099511627776), ((1612110812817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9b71f7a8a6627c4d : q11EdgeS002G018082P04AtanSeries.lo = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50c6b2cb73b1e559 : q11EdgeS002G018082P04AtanSeries.hi = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanSeries_exact : atser q11EdgeS002G018082P04AtanRatio = q11EdgeS002G018082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P04AtanRatio q11EdgeS002G018082P04AtanDown q11EdgeS002G018082P04AtanUp q11EdgeS002G018082P04AtanH0 q11EdgeS002G018082P04AtanP6 q11EdgeS002G018082P04AtanSeries
    q11EdgeS002G018082P04AtanDown_exact q11EdgeS002G018082P04AtanUp_exact q11EdgeS002G018082P04AtanH0_exact q11EdgeS002G018082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04AtanDown = N3.frac (115419180705) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P04AtanUp = N3.frac (57709590353) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G018082P04AtanH0 = N3.frac (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1a643177339fda3
  have hBridge7 : q11EdgeS002G018082P04AtanP6 = N3.frac (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_debd729617dd3dac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115419180705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115419180705 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (115419180705 : Int) * (198107693376379954798892631741668226605943619819338557809403934486503941629848597503800988159148083953297171504251994321977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (22865427660859129581673120596884623924788295482970056457377681662835779822670267497082018176698278000660117018414637608504897315853785 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanH0) = N3.frac (22865427660859129581673120596884623924788295482970056457377681662835779822670267497082018176698278000660117018414637608504897315853785) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115419180705 : Int) * (5589022347040244982542137473595147557594703572260425404636056754055545187495639422526665494320715976983580519119824027413886962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) = N3.frac (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) / (13 : Rat)) = N3.frac (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((22865427660859129581673120596884623924788295482970056457377681662835779822670267497082018176698278000660117018414637608504897315853785 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanH0) - ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) / (13 : Rat))) = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((22865427660859129581673120596884623924788295482970056457377681662835779822670267497082018176698278000660117018414637608504897315853785 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (645080380237321257547500535341830501961162486757635065097861779254972711602852312908127052370090868572448500754208676967884293196316676025390625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (359353876384710444462714232395908264734514572516022734938833029890830438736146862097809250071665379413736504584786249077561844537628012410730594885225337268205 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanH0) + ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) / (13 : Rat))) = N3.frac (359353876384710444462714232395908264734514572516022734938833029890830438736146862097809250071665379413736504584786249077561844537628012410730594885225337268205) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57709590353 : Int) * 1099511627776 - (115419180705 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G018082P04AtanUp - q11EdgeS002G018082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((359353876384710444462714232395908264734514572516022734938833029890830438736146862097809250071665379413736504584786249077561844537628012410730594885225337268205 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanH0) + ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P04AtanUp - q11EdgeS002G018082P04AtanDown)) = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P04AtanSeries.lo = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b71f7a8a6627c4d
  have hBridge52 : q11EdgeS002G018082P04AtanSeries.hi = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50c6b2cb73b1e559
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanH0) - ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) / (13 : Rat))) = q11EdgeS002G018082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanH0) + ((q11EdgeS002G018082P04AtanDown * q11EdgeS002G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P04AtanUp - q11EdgeS002G018082P04AtanDown)) = q11EdgeS002G018082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6f756c18de2f9587 : q11EdgeS002G018082P04AtanShifted.lo = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d91e4d15e4540d49 : q11EdgeS002G018082P04AtanShifted.hi = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanShifted_exact : atanS q11EdgeS002G018082P04AtanReduced = q11EdgeS002G018082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P04AtanReduced q11EdgeS002G018082P04AtanRatio q11EdgeS002G018082P04AtanIndex q11EdgeS002G018082P04AtanSeries q11EdgeS002G018082P04AtanShifted
    q11EdgeS002G018082P04AtanIndex_exact q11EdgeS002G018082P04AtanRatio_exact q11EdgeS002G018082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04AtanSeries.lo = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b71f7a8a6627c4d
  have hBridge5 : q11EdgeS002G018082P04AtanSeries.hi = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50c6b2cb73b1e559
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P04AtanSeries.lo) = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P04AtanSeries.hi) = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P04AtanShifted.lo = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f756c18de2f9587
  have hBridge17 : q11EdgeS002G018082P04AtanShifted.hi = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d91e4d15e4540d49
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P04AtanSeries.lo) = q11EdgeS002G018082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P04AtanSeries.hi) = q11EdgeS002G018082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0c5a1c731a72331e : q11EdgeS002G018082P04AtanPositive.lo = N3.frac (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc9fc6ce9e364693 : q11EdgeS002G018082P04AtanPositive.hi = N3.frac (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P04AtanPositive_exact : atanP q11EdgeS002G018082P04AtanMagnitude = q11EdgeS002G018082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P04AtanMagnitude q11EdgeS002G018082P04AtanReduced q11EdgeS002G018082P04AtanShifted q11EdgeS002G018082P04AtanPositive
    q11EdgeS002G018082P04AtanReduced_exact q11EdgeS002G018082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04AtanMagnitude = N3.frac (129003314001589492571) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (129003314001589492571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115461431920339492570 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P04AtanShifted.lo = N3.frac (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f756c18de2f9587
  have hBridge24 : q11EdgeS002G018082P04AtanShifted.hi = N3.frac (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d91e4d15e4540d49
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (359353876387835314761580540619521243561537531988077081679640666012840454852731859208367835457405805822903060047917235835614372567146355834385562458816933734381 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P04AtanShifted.hi) = N3.frac (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (359353876384611102084157684922245949652071930618720715915872354090805368022141596300222410815477527847671510591026092008445696401374958229578362117117427111955 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P04AtanShifted.lo) = N3.frac (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P04AtanPositive.lo = N3.frac (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5a1c731a72331e
  have hBridge46 : q11EdgeS002G018082P04AtanPositive.hi = N3.frac (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc9fc6ce9e364693
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P04AtanShifted.hi) = q11EdgeS002G018082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P04AtanShifted.lo) = q11EdgeS002G018082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P04AtanValue_exact : atanI q11EdgeS002G018082P04AtanArgument = q11EdgeS002G018082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P04AtanArgument q11EdgeS002G018082P04AtanMagnitude q11EdgeS002G018082P04AtanPositive q11EdgeS002G018082P04AtanValue
    q11EdgeS002G018082P04AtanMagnitude_exact q11EdgeS002G018082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04AtanArgument = N3.frac (129003314001589492571) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (129003314001589492571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129003314001589492571 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P04AtanPositive.lo = N3.frac (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5a1c731a72331e
  have hBridge10 : q11EdgeS002G018082P04AtanPositive.hi = N3.frac (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc9fc6ce9e364693
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1612110812815 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145928158930284873295606081121859399291290846055694607683278847198085930932799619155005941446464620668650834410011793631347529899063593680668809954837559288901416527748661248 rfl
  have hInt13 : (480426521057911663318553990663840875760106363261649597057879898154264750125229821812270828472922239372877118201401970016988877895731299515170292615711889094574914364137749923 : Int) * 1099511627776 < ((1612110812815 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181738240920118927892714207530583275845595022753216177743998618748337062087308303788809394795358385462152922671156969476675117481179534163969375656858978311098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P04AtanPositive.lo) = N3.frac (1612110812815) 1099511627776 := root129_rdn_cert (1612110812815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1612110812817 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156344964125380989004995482787936584779294172249122692620075121992507021103621142445512949096025225584753779503393541060977550411984546114440727550316568767319828135344603135 rfl
  have hInt17 : (480426521058219148202301283358099770177030630851128810037195186102934537400315262230014248736058236405583212462346950051912370345017624822257723390082921573247606329793888861 : Int) * 1099511627776 ≤ (1612110812817 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171321435725022812183324805864506090357591696559788092807202343953915971916486780498302387145797780546049977577775222047045096968258581730197458061379968832680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G018082P04AtanPositive.hi) = N3.frac (1612110812817) 1099511627776 := root129_rup_cert (1612110812817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P04AtanValue.lo = N3.frac (1612110812815) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082P04AtanValue.hi = N3.frac (1612110812817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612110812815 : Int) * 1099511627776 = (1612110812815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P04AtanPositive.lo) = q11EdgeS002G018082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612110812817 : Int) * 1099511627776 = (1612110812817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P04AtanPositive.hi) = q11EdgeS002G018082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P04 : EV := ⟨⟨((-311213381345 : Rat) / 549755813888), ((-622426761161 : Rat) / 1099511627776)⟩, ⟨((1102358280547 : Rat) / 2199023255552), ((137794785301 : Rat) / 274877906944)⟩, ⟨((1612110812815 : Rat) / 1099511627776), ((1612110812817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082P04AtU_exact : edge q11EdgeS002G018082P04U q11EdgeS002G018082Y = q11EdgeS002G018082P04 := by
  refine q11Edge082_exact q11EdgeS002G018082P04U q11EdgeS002G018082Y q11EdgeS002G018082P04LogArgument q11EdgeS002G018082P04AtanArgument q11EdgeS002G018082P04LogValue q11EdgeS002G018082P04AtanValue q11EdgeS002G018082P04
    q11EdgeS002G018082P04LogArgument_exact q11EdgeS002G018082P04AtanArgument_exact q11EdgeS002G018082P04LogValue_exact q11EdgeS002G018082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P04U = N3.frac (129003314001589492571) (78572607196634645000) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (78572607196634645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78572607196634644999 rfl
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (129003314001589492571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129003314001589492571 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P04LogValue.lo = N3.frac (1102358280547) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082P04LogValue.hi = N3.frac (137794785301) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1102358280547 : Int) * (2199023255552 : Int) = (1102358280547 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) = N3.frac (1102358280547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (137794785301 : Int) * (274877906944 : Int) = (137794785301 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) = N3.frac (137794785301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P04AtanValue.lo = N3.frac (1612110812815) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082P04AtanValue.hi = N3.frac (1612110812817) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1102358280547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1096664975005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1096664975005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129003314001589492571 : Int) * (-1096664975005 : Int) * (34556598094950404253242359808000 : Int) = (-28294683225023061480129269637571 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) - (1 : Rat))) = N3.frac (-28294683225023061480129269637571) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1612110812815 : Int) * (1079893690467200132913823744 : Int) = (272887681613110267140234375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.lo) = N3.frac (272887681613110267140234375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-28294683225023061480129269637571 : Int) * 1079893690467200132913823744 + (272887681613110267140234375 : Int) * 34556598094950404253242359808000) * (34556598094950404253242359808000 : Int) = (-19562277413403532931641769637571 : Int) * 34556598094950404253242359808000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.lo)) = N3.frac (-19562277413403532931641769637571) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((137794785301 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-137083121643 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) - (1 : Rat)) = N3.frac (-137083121643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129003314001589492571 : Int) * (-137083121643 : Int) * (21597873809344002658276474880000 : Int) = (-17684176985630017505461037814153 : Int) * 78572607196634645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) - (1 : Rat))) = N3.frac (-17684176985630017505461037814153) (21597873809344002658276474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1612110812817 : Int) * (1079893690467200132913823744 : Int) = (272887681613448814192265625 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.hi) = N3.frac (272887681613448814192265625) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-17684176985630017505461037814153 : Int) * 1079893690467200132913823744 + (272887681613448814192265625 : Int) * 21597873809344002658276474880000) * (21597873809344002658276474880000 : Int) = (-12226423353361041221615725314153 : Int) * 21597873809344002658276474880000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.hi)) = N3.frac (-12226423353361041221615725314153) (21597873809344002658276474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34556598094950404253242359808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-622426762690 : Int) * 34556598094950404253242359808000 ≤ (-19562277413403532931641769637571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2403981433785480950706186747904 rfl
  have hInt80 : (-19562277413403532931641769637571 : Int) * 1099511627776 < ((-622426762690 : Int)+1) * 34556598094950404253242359808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32152616661164923302536173060095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.lo))) = N3.frac (-622426762690) 1099511627776 := root129_rdn_cert (-622426762690 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21597873809344002658276474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-622426761161 : Int)-1) * 21597873809344002658276474880000 < (-12226423353361041221615725314153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3075792279202835773798609846271 rfl
  have hInt84 : (-12226423353361041221615725314153 : Int) * 1099511627776 ≤ (-622426761161 : Int) * 21597873809344002658276474880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18522081530141166884477865033728 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.hi))) = N3.frac (-622426761161) 1099511627776 := root129_rup_cert (-622426761161 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P04.g.lo = N3.frac (-311213381345) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-622426762690 : Int) * 549755813888 = (-311213381345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.lo))) = q11EdgeS002G018082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P04.g.hi = N3.frac (-622426761161) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-622426761161 : Int) * 1099511627776 = (-622426761161 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P04AtanValue.hi))) = q11EdgeS002G018082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P04.l.lo = N3.frac (1102358280547) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1102358280547 : Int) * 2199023255552 = (1102358280547 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.lo) = q11EdgeS002G018082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P04.l.hi = N3.frac (137794785301) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (137794785301 : Int) * 274877906944 = (137794785301 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P04LogValue.hi) = q11EdgeS002G018082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P04.a.lo = N3.frac (1612110812815) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1612110812815 : Int) * 1099511627776 = (1612110812815 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082P04AtanValue.lo = q11EdgeS002G018082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P04.a.hi = N3.frac (1612110812817) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1612110812817 : Int) * 1099511627776 = (1612110812817 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082P04AtanValue.hi = q11EdgeS002G018082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P04_exact : edge (q11EdgeS002G018082X - pinnedEdge 4) q11EdgeS002G018082Y = q11EdgeS002G018082P04 := by
  rw [q11EdgeS002G018082P04U_exact]
  exact q11EdgeS002G018082P04AtU_exact

end Li2Lean.P0.Q11Data
end
