/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082P04U : Rat := ((8204602193095605909851 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082P04LogArgument : Rat := ((69569895276183468822286190296484437538842201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082P04AtanArgument : Rat := ((8204602193095605909851 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082P04U_exact : q11EdgeS003G018082X - pinnedEdge 4 = q11EdgeS003G018082P04U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (24 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (8204602193095605909851 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 4) = N3.frac (8204602193095605909851) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P04U = N3.frac (8204602193095605909851) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8204602193095605909851 : Int) * 5085978456903348245000 = (8204602193095605909851 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 4) = q11EdgeS003G018082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P04LogArgument_exact : q11EdgeS003G018082P04U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P04LogArgument := by
  have hBridge1 : q11EdgeS003G018082P04U = N3.frac (8204602193095605909851) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8204602193095605909851 : Int) * (8204602193095605909851 : Int) * (25867176864084963361486857491744580025000000 : Int) = (67315497146949226164263690296484437538842201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082P04U * q11EdgeS003G018082P04U) = N3.frac (67315497146949226164263690296484437538842201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04U ^ 2) = (q11EdgeS003G018082P04U * q11EdgeS003G018082P04U) := pow_two q11EdgeS003G018082P04U
  have hBridge8 : (q11EdgeS003G018082P04U ^ 2) = N3.frac (67315497146949226164263690296484437538842201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((67315497146949226164263690296484437538842201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (69569895276183468822286190296484437538842201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P04U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (69569895276183468822286190296484437538842201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P04LogArgument = N3.frac (69569895276183468822286190296484437538842201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69569895276183468822286190296484437538842201 : Int) * 25867176864084963361486857491744580025000000 = (69569895276183468822286190296484437538842201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P04U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P04AtanArgument_exact : q11EdgeS003G018082P04U / q11EdgeS003G018082Y = q11EdgeS003G018082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P04U = N3.frac (8204602193095605909851) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8204602193095605909851 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (8204602193095605909851 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P04U / q11EdgeS003G018082Y) = N3.frac (8204602193095605909851) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P04AtanArgument = N3.frac (8204602193095605909851) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8204602193095605909851 : Int) * 1501465327350000000000 = (8204602193095605909851 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P04U / q11EdgeS003G018082Y) = q11EdgeS003G018082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P04LogK : Int := 2
def q11EdgeS003G018082P04LogDown : Rat := ((184821359713 : Rat) / 274877906944)
def q11EdgeS003G018082P04LogUp : Rat := ((739285438853 : Rat) / 1099511627776)
def q11EdgeS003G018082P04LogY : Rat := ((-90056547231 : Rat) / 459699266657)
theorem q11EdgeS003G018082P04LogK_exact : logRed q11EdgeS003G018082P04LogArgument = q11EdgeS003G018082P04LogK := by
  have hBridge1 : q11EdgeS003G018082P04LogArgument = N3.frac (69569895276183468822286190296484437538842201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5901535978948914570707007545443751786002199 : Int) * 69569895276183468822286190296484437538842201 + (15872209100412339410302839994863016624703556 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P04LogArgument.num = (69569895276183468822286190296484437538842201 : Int) ∧ q11EdgeS003G018082P04LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-5901535978948914570707007545443751786002199) (15872209100412339410302839994863016624703556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69569895276183468822286190296484437538842201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69569895276183468822286190296484437538842201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69569895276183468822286190296484437538842201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51734353728169926722973714983489160050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69569895276183468822286190296484437538842201 : Int) * 1 * (51734353728169926722973714983489160050000000 : Int) = (69569895276183468822286190296484437538842201 : Int) * 25867176864084963361486857491744580025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P04LogArgument / pow2z (1 : Int)) = N3.frac (69569895276183468822286190296484437538842201) (51734353728169926722973714983489160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51734353728169926722973714983489160050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51734353728169926722973714983489160049999999 rfl
  have hInt41 : (4 : Int) * 51734353728169926722973714983489160050000000 < (69569895276183468822286190296484437538842201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1772270915870699574963710955496672416526602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G018082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69569895276183468822286190296484437538842201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G018082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G018082P04LogDown_exact : rdn (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK) = q11EdgeS003G018082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogArgument = N3.frac (69569895276183468822286190296484437538842201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69569895276183468822286190296484437538842201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (69569895276183468822286190296484437538842201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK) = N3.frac (69569895276183468822286190296484437538842201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103468707456339853445947429966978320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (739285438852 : Int) * 103468707456339853445947429966978320100000000 ≤ (69569895276183468822286190296484437538842201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12925705169424534554196725085955122712574976 rfl
  have hInt18 : (69569895276183468822286190296484437538842201 : Int) * 1099511627776 < ((739285438852 : Int)+1) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90543002286915318891750704881023197387425023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK)) = N3.frac (739285438852) 1099511627776 := root129_rdn_cert (739285438852 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P04LogDown = N3.frac (184821359713) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (739285438852 : Int) * 274877906944 = (184821359713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK)) = q11EdgeS003G018082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P04LogUp_exact : rup (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK) = q11EdgeS003G018082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogArgument = N3.frac (69569895276183468822286190296484437538842201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69569895276183468822286190296484437538842201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (69569895276183468822286190296484437538842201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK) = N3.frac (69569895276183468822286190296484437538842201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103468707456339853445947429966978320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((739285438853 : Int)-1) * 103468707456339853445947429966978320100000000 < (69569895276183468822286190296484437538842201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12925705169424534554196725085955122712574975 rfl
  have hInt18 : (69569895276183468822286190296484437538842201 : Int) * 1099511627776 ≤ (739285438853 : Int) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90543002286915318891750704881023197387425024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK)) = N3.frac (739285438853) 1099511627776 := root129_rup_cert (739285438853 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P04LogUp = N3.frac (739285438853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (739285438853 : Int) * 1099511627776 = (739285438853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P04LogArgument / pow2z q11EdgeS003G018082P04LogK)) = q11EdgeS003G018082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P04LogY_exact : logCoordinate q11EdgeS003G018082P04LogDown = q11EdgeS003G018082P04LogY := by
  have hBridge1 : q11EdgeS003G018082P04LogDown = N3.frac (184821359713) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((184821359713 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-90056547231 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P04LogDown - (1 : Rat)) = N3.frac (-90056547231) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((184821359713 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (459699266657 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P04LogDown + (1 : Rat)) = N3.frac (459699266657) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90056547231 : Int) * 274877906944 * (459699266657 : Int) = (-90056547231 : Int) * 274877906944 * (459699266657 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P04LogDown - (1 : Rat)) / (q11EdgeS003G018082P04LogDown + (1 : Rat))) = N3.frac (-90056547231) (459699266657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P04LogDown = ((q11EdgeS003G018082P04LogDown - (1 : Rat)) / (q11EdgeS003G018082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P04LogDown = N3.frac (-90056547231) (459699266657) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt23 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90056547231 : Int) * 459699266657 = (-90056547231 : Int) * 459699266657 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P04LogDown = q11EdgeS003G018082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P04LogH0 : Rat := ((23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524 : Rat) / 23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695)
def q11EdgeS003G018082P04LogH1 : Rat := ((112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367 : Rat) / 329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165)
def q11EdgeS003G018082P04LogH2 : Rat := ((106742449305648729571458545363861568345523719980025509599265414233852064 : Rat) / 519045649321500035439256130135577626371564826548645279345102168422344695)
def q11EdgeS003G018082P04LogH3 : Rat := ((506356993001627217895416725488447302402792616375 : Rat) / 3438634125894668910999670373110840485677491862477)
def q11EdgeS003G018082P04LogH4 : Rat := ((2397549208707343515418388 : Rat) / 20921018160733375603609251)
def q11EdgeS003G018082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P04LogP1 : Rat := ((8110181699169333767361 : Rat) / 211323415764983591955649)
def q11EdgeS003G018082P04LogP2 : Rat := ((65775047193541181843176485377446669268904321 : Rat) / 44657586050580115727268446404036889424383011201)
def q11EdgeS003G018082P04LogP3 : Rat := ((533447584011056940526990918163314528613343706526386331243581666881 : Rat) / 9437193624027273371622838729737775024937542300884459624456403062224449)
def q11EdgeS003G018082P04LogP4 : Rat := ((4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041 : Rat) / 1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401)
def q11EdgeS003G018082P04LogP5 : Rat := ((35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801 : Rat) / 421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249)
def q11EdgeS003G018082P04LogP6 : Rat := ((284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161 : Rat) / 89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601)
theorem q11EdgeS003G018082P04LogH6_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 6 0 = q11EdgeS003G018082P04LogH6 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P04LogH5_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 5 1 = q11EdgeS003G018082P04LogH5 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8110181699169333767361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211323415764983591955649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH6)) = q11EdgeS003G018082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 5 0 q11EdgeS003G018082P04LogH6 q11EdgeS003G018082P04LogH5 q11EdgeS003G018082P04LogH6_exact hBridge32
theorem q11EdgeS003G018082P04LogH4_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 4 2 = q11EdgeS003G018082P04LogH4 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH4 = N3.frac (2397549208707343515418388) (20921018160733375603609251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2324557573414819511512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8110181699169333767361 : Int) * (1 : Int) * (2324557573414819511512139 : Int) = (8110181699169333767361 : Int) * 211323415764983591955649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH5) = N3.frac (8110181699169333767361) (2324557573414819511512139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2324557573414819511512139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20921018160733375603609251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2324557573414819511512139 + (8110181699169333767361 : Int) * 9) * (20921018160733375603609251 : Int) = (2397549208707343515418388 : Int) * 9 * 2324557573414819511512139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH5)) = N3.frac (2397549208707343515418388) (20921018160733375603609251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20921018160733375603609251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20921018160733375603609251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2397549208707343515418388 : Int) * 20921018160733375603609251 = (2397549208707343515418388 : Int) * 20921018160733375603609251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH5)) = q11EdgeS003G018082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 4 1 q11EdgeS003G018082P04LogH5 q11EdgeS003G018082P04LogH4 q11EdgeS003G018082P04LogH5_exact hBridge32
theorem q11EdgeS003G018082P04LogH3_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 3 3 = q11EdgeS003G018082P04LogH3 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH3 = N3.frac (506356993001627217895416725488447302402792616375) (3438634125894668910999670373110840485677491862477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P04LogH4 = N3.frac (2397549208707343515418388) (20921018160733375603609251) := rfl
  have hInt19 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20921018160733375603609251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491233446556381272999952910444405783668213123211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8110181699169333767361 : Int) * (2397549208707343515418388 : Int) * (491233446556381272999952910444405783668213123211 : Int) = (2160506635035134985066259292005931247797070452 : Int) * 211323415764983591955649 * 20921018160733375603609251 := rfl
  have hBridge23 : ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH4) = N3.frac (2160506635035134985066259292005931247797070452) (491233446556381272999952910444405783668213123211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491233446556381272999952910444405783668213123211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3438634125894668910999670373110840485677491862477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491233446556381272999952910444405783668213123211 + (2160506635035134985066259292005931247797070452 : Int) * 7) * (3438634125894668910999670373110840485677491862477 : Int) = (506356993001627217895416725488447302402792616375 : Int) * 7 * 491233446556381272999952910444405783668213123211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH4)) = N3.frac (506356993001627217895416725488447302402792616375) (3438634125894668910999670373110840485677491862477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3438634125894668910999670373110840485677491862477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3438634125894668910999670373110840485677491862477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (506356993001627217895416725488447302402792616375 : Int) * 3438634125894668910999670373110840485677491862477 = (506356993001627217895416725488447302402792616375 : Int) * 3438634125894668910999670373110840485677491862477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH4)) = q11EdgeS003G018082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 3 2 q11EdgeS003G018082P04LogH4 q11EdgeS003G018082P04LogH3 q11EdgeS003G018082P04LogH4_exact hBridge32
theorem q11EdgeS003G018082P04LogH2_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 2 4 = q11EdgeS003G018082P04LogH2 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH2 = N3.frac (106742449305648729571458545363861568345523719980025509599265414233852064) (519045649321500035439256130135577626371564826548645279345102168422344695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P04LogH3 = N3.frac (506356993001627217895416725488447302402792616375) (3438634125894668910999670373110840485677491862477) := rfl
  have hInt19 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3438634125894668910999670373110840485677491862477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103809129864300007087851226027115525274312965309729055869020433684468939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8110181699169333767361 : Int) * (506356993001627217895416725488447302402792616375 : Int) * (103809129864300007087851226027115525274312965309729055869020433684468939 : Int) = (586663888269744496721463867349208614242150934059290746048996109876625 : Int) * 211323415764983591955649 * 3438634125894668910999670373110840485677491862477 := rfl
  have hBridge23 : ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH3) = N3.frac (586663888269744496721463867349208614242150934059290746048996109876625) (103809129864300007087851226027115525274312965309729055869020433684468939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103809129864300007087851226027115525274312965309729055869020433684468939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519045649321500035439256130135577626371564826548645279345102168422344695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103809129864300007087851226027115525274312965309729055869020433684468939 + (586663888269744496721463867349208614242150934059290746048996109876625 : Int) * 5) * (519045649321500035439256130135577626371564826548645279345102168422344695 : Int) = (106742449305648729571458545363861568345523719980025509599265414233852064 : Int) * 5 * 103809129864300007087851226027115525274312965309729055869020433684468939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH3)) = N3.frac (106742449305648729571458545363861568345523719980025509599265414233852064) (519045649321500035439256130135577626371564826548645279345102168422344695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519045649321500035439256130135577626371564826548645279345102168422344695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519045649321500035439256130135577626371564826548645279345102168422344695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106742449305648729571458545363861568345523719980025509599265414233852064 : Int) * 519045649321500035439256130135577626371564826548645279345102168422344695 = (106742449305648729571458545363861568345523719980025509599265414233852064 : Int) * 519045649321500035439256130135577626371564826548645279345102168422344695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH3)) = q11EdgeS003G018082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 2 3 q11EdgeS003G018082P04LogH3 q11EdgeS003G018082P04LogH2 q11EdgeS003G018082P04LogH3_exact hBridge32
theorem q11EdgeS003G018082P04LogH1_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 1 5 = q11EdgeS003G018082P04LogH1 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH1 = N3.frac (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367) (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P04LogH2 = N3.frac (106742449305648729571458545363861568345523719980025509599265414233852064) (519045649321500035439256130135577626371564826548645279345102168422344695) := rfl
  have hInt19 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519045649321500035439256130135577626371564826548645279345102168422344695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109686499552573225618557896825326281169800309029052968421670310659915740877013016571545030432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8110181699169333767361 : Int) * (106742449305648729571458545363861568345523719980025509599265414233852064 : Int) * (109686499552573225618557896825326281169800309029052968421670310659915740877013016571545030432055 : Int) = (865700658883182684971309265303589950111403782263233048769916133572368597716545139456265683104 : Int) * 211323415764983591955649 * 519045649321500035439256130135577626371564826548645279345102168422344695 := rfl
  have hBridge23 : ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH2) = N3.frac (865700658883182684971309265303589950111403782263233048769916133572368597716545139456265683104) (109686499552573225618557896825326281169800309029052968421670310659915740877013016571545030432055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109686499552573225618557896825326281169800309029052968421670310659915740877013016571545030432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109686499552573225618557896825326281169800309029052968421670310659915740877013016571545030432055 + (865700658883182684971309265303589950111403782263233048769916133572368597716545139456265683104 : Int) * 3) * (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 : Int) = (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367 : Int) * 3 * 109686499552573225618557896825326281169800309029052968421670310659915740877013016571545030432055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH2)) = N3.frac (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367) (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367 : Int) * 329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 = (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367 : Int) * 329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH2)) = q11EdgeS003G018082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 1 4 q11EdgeS003G018082P04LogH2 q11EdgeS003G018082P04LogH1 q11EdgeS003G018082P04LogH2_exact hBridge32
theorem q11EdgeS003G018082P04LogH0_exact : hsum (q11EdgeS003G018082P04LogY ^ 2) 0 6 = q11EdgeS003G018082P04LogH0 := by
  have hBridge1 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt2 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge6 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge8 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P04LogH0 = N3.frac (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524) (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P04LogH1 = N3.frac (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367) (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165) := rfl
  have hInt19 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8110181699169333767361 : Int) * (112283601529222773673471824621237051020134520375842667567980059060632846670162651989913827481367 : Int) * (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) = (303546803413041452666804942278553723750608338135926316937806989981592546465428824057795187412838926227899962713420829 : Int) * 211323415764983591955649 * 329059498657719676855673690475978843509400927087158905265010931979747222631039049714635091296165 := rfl
  have hBridge23 : ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH1) = N3.frac (303546803413041452666804942278553723750608338135926316937806989981592546465428824057795187412838926227899962713420829) (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 + (303546803413041452666804942278553723750608338135926316937806989981592546465428824057795187412838926227899962713420829 : Int) * 1) * (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) = (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524 : Int) * 1 * 23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH1)) = N3.frac (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524) (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524 : Int) * 23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 = (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524 : Int) * 23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P04LogY ^ 2) * q11EdgeS003G018082P04LogH1)) = q11EdgeS003G018082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 0 5 q11EdgeS003G018082P04LogH1 q11EdgeS003G018082P04LogH0 q11EdgeS003G018082P04LogH1_exact hBridge32
theorem q11EdgeS003G018082P04LogP0_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P04LogP0 := by
  have hBridge1 : q11EdgeS003G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P04LogP1_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P04LogP1 := by
  have hBridge1 : q11EdgeS003G018082P04LogP1 = N3.frac (8110181699169333767361) (211323415764983591955649) := rfl
  have hBridge2 : q11EdgeS003G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt4 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge8 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge10 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8110181699169333767361 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 1 * 211323415764983591955649 := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogP0 * (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8110181699169333767361 : Int) * 211323415764983591955649 = (8110181699169333767361 : Int) * 211323415764983591955649 := rfl
  have hBridge19 : (q11EdgeS003G018082P04LogP0 * (q11EdgeS003G018082P04LogY ^ 2)) = q11EdgeS003G018082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 0 q11EdgeS003G018082P04LogP0 q11EdgeS003G018082P04LogP1 q11EdgeS003G018082P04LogP0_exact hBridge19
theorem q11EdgeS003G018082P04LogP2_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P04LogP2 := by
  have hBridge1 : q11EdgeS003G018082P04LogP2 = N3.frac (65775047193541181843176485377446669268904321) (44657586050580115727268446404036889424383011201) := rfl
  have hBridge2 : q11EdgeS003G018082P04LogP1 = N3.frac (8110181699169333767361) (211323415764983591955649) := rfl
  have hBridge3 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt4 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge8 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge10 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge9.trans hBridge8
  have hInt11 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44657586050580115727268446404036889424383011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8110181699169333767361 : Int) * (8110181699169333767361 : Int) * (44657586050580115727268446404036889424383011201 : Int) = (65775047193541181843176485377446669268904321 : Int) * 211323415764983591955649 * 211323415764983591955649 := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogP1 * (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (65775047193541181843176485377446669268904321) (44657586050580115727268446404036889424383011201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44657586050580115727268446404036889424383011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44657586050580115727268446404036889424383011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65775047193541181843176485377446669268904321 : Int) * 44657586050580115727268446404036889424383011201 = (65775047193541181843176485377446669268904321 : Int) * 44657586050580115727268446404036889424383011201 := rfl
  have hBridge19 : (q11EdgeS003G018082P04LogP1 * (q11EdgeS003G018082P04LogY ^ 2)) = q11EdgeS003G018082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 1 q11EdgeS003G018082P04LogP1 q11EdgeS003G018082P04LogP2 q11EdgeS003G018082P04LogP1_exact hBridge19
theorem q11EdgeS003G018082P04LogP3_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P04LogP3 := by
  have hBridge1 : q11EdgeS003G018082P04LogP3 = N3.frac (533447584011056940526990918163314528613343706526386331243581666881) (9437193624027273371622838729737775024937542300884459624456403062224449) := rfl
  have hBridge2 : q11EdgeS003G018082P04LogP2 = N3.frac (65775047193541181843176485377446669268904321) (44657586050580115727268446404036889424383011201) := rfl
  have hBridge3 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt4 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge8 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge10 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge9.trans hBridge8
  have hInt11 : (44657586050580115727268446404036889424383011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9437193624027273371622838729737775024937542300884459624456403062224449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65775047193541181843176485377446669268904321 : Int) * (8110181699169333767361 : Int) * (9437193624027273371622838729737775024937542300884459624456403062224449 : Int) = (533447584011056940526990918163314528613343706526386331243581666881 : Int) * 44657586050580115727268446404036889424383011201 * 211323415764983591955649 := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogP2 * (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (533447584011056940526990918163314528613343706526386331243581666881) (9437193624027273371622838729737775024937542300884459624456403062224449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9437193624027273371622838729737775024937542300884459624456403062224449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9437193624027273371622838729737775024937542300884459624456403062224449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (533447584011056940526990918163314528613343706526386331243581666881 : Int) * 9437193624027273371622838729737775024937542300884459624456403062224449 = (533447584011056940526990918163314528613343706526386331243581666881 : Int) * 9437193624027273371622838729737775024937542300884459624456403062224449 := rfl
  have hBridge19 : (q11EdgeS003G018082P04LogP2 * (q11EdgeS003G018082P04LogY ^ 2)) = q11EdgeS003G018082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 2 q11EdgeS003G018082P04LogP2 q11EdgeS003G018082P04LogP3 q11EdgeS003G018082P04LogP2_exact hBridge19
theorem q11EdgeS003G018082P04LogP4_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P04LogP4 := by
  have hBridge1 : q11EdgeS003G018082P04LogP4 = N3.frac (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041) (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401) := rfl
  have hBridge2 : q11EdgeS003G018082P04LogP3 = N3.frac (533447584011056940526990918163314528613343706526386331243581666881) (9437193624027273371622838729737775024937542300884459624456403062224449) := rfl
  have hBridge3 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt4 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge8 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge10 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge9.trans hBridge8
  have hInt11 : (9437193624027273371622838729737775024937542300884459624456403062224449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (533447584011056940526990918163314528613343706526386331243581666881 : Int) * (8110181699169333767361 : Int) * (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 : Int) = (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041 : Int) * 9437193624027273371622838729737775024937542300884459624456403062224449 * 211323415764983591955649 := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogP3 * (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041) (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041 : Int) * 1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 = (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041 : Int) * 1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 := rfl
  have hBridge19 : (q11EdgeS003G018082P04LogP3 * (q11EdgeS003G018082P04LogY ^ 2)) = q11EdgeS003G018082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 3 q11EdgeS003G018082P04LogP3 q11EdgeS003G018082P04LogP4 q11EdgeS003G018082P04LogP3_exact hBridge19
theorem q11EdgeS003G018082P04LogP5_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P04LogP5 := by
  have hBridge1 : q11EdgeS003G018082P04LogP5 = N3.frac (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801) (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249) := rfl
  have hBridge2 : q11EdgeS003G018082P04LogP4 = N3.frac (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041) (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401) := rfl
  have hBridge3 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt4 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge8 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge10 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge9.trans hBridge8
  have hInt11 : (1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4326356833312569701799148979246242076018378467660008605376720506373011554623031852471041 : Int) * (8110181699169333767361 : Int) * (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 : Int) = (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801 : Int) * 1994299991864967738519234487733205112178187436891872153121278375634831652309327574028091462401 * 211323415764983591955649 := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogP4 * (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801) (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801 : Int) * 421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 = (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801 : Int) * 421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 := rfl
  have hBridge19 : (q11EdgeS003G018082P04LogP4 * (q11EdgeS003G018082P04LogY ^ 2)) = q11EdgeS003G018082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 4 q11EdgeS003G018082P04LogP4 q11EdgeS003G018082P04LogP5 q11EdgeS003G018082P04LogP4_exact hBridge19
theorem q11EdgeS003G018082P04LogP6_exact : (q11EdgeS003G018082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P04LogP6 := by
  have hBridge1 : q11EdgeS003G018082P04LogP6 = N3.frac (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161) (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601) := rfl
  have hBridge2 : q11EdgeS003G018082P04LogP5 = N3.frac (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801) (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249) := rfl
  have hBridge3 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hInt4 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge8 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge10 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge9.trans hBridge8
  have hInt11 : (421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35087540013607794643726168758138957535847483608905850922111983210650530821810537430284206065437483129683492801 : Int) * (8110181699169333767361 : Int) * (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 : Int) = (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161 : Int) * 421442286340983972582696275770914088546313273295464798733594339790703539278076719758385677840007747991330039943053249 * 211323415764983591955649 := rfl
  have hBridge15 : (q11EdgeS003G018082P04LogP5 * (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161) (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161 : Int) * 89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 = (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161 : Int) * 89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 := rfl
  have hBridge19 : (q11EdgeS003G018082P04LogP5 * (q11EdgeS003G018082P04LogY ^ 2)) = q11EdgeS003G018082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04LogY ^ 2) 5 q11EdgeS003G018082P04LogP5 q11EdgeS003G018082P04LogP6 q11EdgeS003G018082P04LogP5_exact hBridge19
def q11EdgeS003G018082P04LogPositive : QI := ⟨((1087809603561 : Rat) / 1099511627776), ((1087809606427 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P04LogPositive_exact : logPos q11EdgeS003G018082P04LogArgument q11EdgeS003G018082P04LogK = q11EdgeS003G018082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P04LogArgument q11EdgeS003G018082P04LogK q11EdgeS003G018082P04LogDown q11EdgeS003G018082P04LogUp q11EdgeS003G018082P04LogY q11EdgeS003G018082P04LogH0 q11EdgeS003G018082P04LogP6 q11EdgeS003G018082P04LogPositive
    q11EdgeS003G018082P04LogDown_exact q11EdgeS003G018082P04LogUp_exact q11EdgeS003G018082P04LogY_exact q11EdgeS003G018082P04LogH0_exact q11EdgeS003G018082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P04LogDown = N3.frac (184821359713) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G018082P04LogUp = N3.frac (739285438853) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P04LogY = N3.frac (-90056547231) (459699266657) := rfl
  have hBridge7 : q11EdgeS003G018082P04LogH0 = N3.frac (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524) (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695) := rfl
  have hBridge8 : q11EdgeS003G018082P04LogP6 = N3.frac (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161) (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (184821359713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184821359712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (459699266657 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459699266656 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90056547231 : Int) * 1 < (0 : Int) * 459699266657 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90056547230 rfl
  have hBridge16 : q11EdgeS003G018082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082P04LogY) = N3.frac (90056547231) (459699266657) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90056547231) (459699266657))
  have hInt18 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90056547231 : Int) * (23482872552167159944715100109678828593797838369386490247285495678470287206759648410769007468613265065751052159581349524 : Int) * (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) = (-2114786421113795350968366761866184707498108344778358483447987111109405809665685339569373210128162255466931949297282352594825368044 : Int) * 459699266657 * 23179325748754118492048295167400274870047230031250563930347688688488694660294219586711212281200426139523152196867928695 := rfl
  have hBridge22 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0) = N3.frac (-2114786421113795350968366761866184707498108344778358483447987111109405809665685339569373210128162255466931949297282352594825368044) (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2114786421113795350968366761866184707498108344778358483447987111109405809665685339569373210128162255466931949297282352594825368044 : Int) * (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) = (-4229572842227590701936733523732369414996216689556716966895974222218811619331370679138746420256324510933863898594564705189650736088 : Int) * 1 * 10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) = N3.frac (-4229572842227590701936733523732369414996216689556716966895974222218811619331370679138746420256324510933863898594564705189650736088) (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40941103309761238168285095658861241894601466015976100969251165392274858770391071310022383635473149297206500586730511701092669543646802163642085210181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90056547231 : Int) * (284566324887233652421232240102141119644846926530836961169942604731409854851465885556097082090694000612977682888039635662526452268161 : Int) * (40941103309761238168285095658861241894601466015976100969251165392274858770391071310022383635473149297206500586730511701092669543646802163642085210181857 : Int) = (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * 459699266657 * 89060623497381021553568816222922856779460572625474900702395630170096747008157086171338759590065528289387019601208673287502206265776053353601 := rfl
  have hBridge32 : ((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) = N3.frac (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191) (40941103309761238168285095658861241894601466015976100969251165392274858770391071310022383635473149297206500586730511701092669543646802163642085210181857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (459699266657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90056547231 : Int) * (-90056547231 : Int) * (211323415764983591955649 : Int) = (8110181699169333767361 : Int) * 459699266657 * 459699266657 := rfl
  have hBridge37 : (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) = N3.frac (8110181699169333767361) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082P04LogY ^ 2) = (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogY) := pow_two q11EdgeS003G018082P04LogY
  have hBridge39 : (q11EdgeS003G018082P04LogY ^ 2) = N3.frac (8110181699169333767361) (211323415764983591955649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 211323415764983591955649 - (8110181699169333767361 : Int) * 1) * (211323415764983591955649 : Int) = (203213234065814258188288 : Int) * 1 * 211323415764983591955649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2)) = N3.frac (203213234065814258188288) (211323415764983591955649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (40941103309761238168285095658861241894601466015976100969251165392274858770391071310022383635473149297206500586730511701092669543646802163642085210181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211323415764983591955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39369863390111757415961465376431887938419403615787464117643682326216061631961520196811590190838195269847807675053519283908712680278998195095486840438784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (203213234065814258188288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * 211323415764983591955649 * (39369863390111757415961465376431887938419403615787464117643682326216061631961520196811590190838195269847807675053519283908712680278998195095486840438784 : Int) = (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * 40941103309761238168285095658861241894601466015976100969251165392274858770391071310022383635473149297206500586730511701092669543646802163642085210181857 * (203213234065814258188288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))) = N3.frac (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191) (39369863390111757415961465376431887938419403615787464117643682326216061631961520196811590190838195269847807675053519283908712680278998195095486840438784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39369863390111757415961465376431887938419403615787464117643682326216061631961520196811590190838195269847807675053519283908712680278998195095486840438784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * (19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 : Int) = (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * 1 * 39369863390111757415961465376431887938419403615787464117643682326216061631961520196811590190838195269847807675053519283908712680278998195095486840438784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2)))) = N3.frac (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191) (19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G018082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G018082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((739285438853 : Int) * 274877906944 - (184821359713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G018082P04LogUp - q11EdgeS003G018082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (739285438852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (184821359713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (739285438852 : Int) = (1 : Int) * 1099511627776 * (184821359713 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082P04LogUp - q11EdgeS003G018082P04LogDown) / q11EdgeS003G018082P04LogDown) = N3.frac (1) (739285438852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4229572842227590701936733523732369414996216689556716966895974222218811619331370679138746420256324510933863898594564705189650736088 : Int) * 19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 - (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * 10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615) * (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) = (-429752589402491672082474370874735839188064348601778319122323411142501503873671735486628667827908671509373415257801979599337203399599998539865199820939177 : Int) * 10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 * 19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) = N3.frac (-429752589402491672082474370874735839188064348601778319122323411142501503873671735486628667827908671509373415257801979599337203399599998539865199820939177) (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-429752589402491672082474370874735839188064348601778319122323411142501503873671735486628667827908671509373415257801979599337203399599998539865199820939177 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560) * (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 : Int) = (102152676585316462141462947898960260280226006923198231662815195517138851549797349452628823243675211968622580374511290072534270921514208758396376291464206997178808576679 : Int) * 1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogK : Rat) * L2.lo)) = N3.frac (102152676585316462141462947898960260280226006923198231662815195517138851549797349452628823243675211968622580374511290072534270921514208758396376291464206997178808576679) (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4229572842227590701936733523732369414996216689556716966895974222218811619331370679138746420256324510933863898594564705189650736088 : Int) * 19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 + (25627060677559248168205338737978404005523379184889505771561449200553375662649892012167897573321868491770967650555681934042345425474508174012191 : Int) * 10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615) * (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) = (-429752586583514997550957072372148578010439907994206608784477776270742091812800412595140546489439938443967881162995538038212190654942001737669300679598167 : Int) * 10655519048305985702203083974280983410940937620320071431398528117133187052972444479867269908107287963974686628573185313374067022615 * 19684931695055878707980732688215943969209701807893732058821841163108030815980760098405795095419097634923903837526759641954356340139499097547743420219392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) = N3.frac (-429752586583514997550957072372148578010439907994206608784477776270742091812800412595140546489439938443967881162995538038212190654942001737669300679598167) (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (739285438852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-429752586583514997550957072372148578010439907994206608784477776270742091812800412595140546489439938443967881162995538038212190654942001737669300679598167 : Int) * 739285438852 + (1 : Int) * 1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560) * (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) = (-429752586582050514164256936282804391104203795070535893403138551571534393067020460733739993893273357494331857896930715470481940092910349600816708122828887 : Int) * 1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 * 739285438852 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogUp - q11EdgeS003G018082P04LogDown) / q11EdgeS003G018082P04LogDown)) = N3.frac (-429752586582050514164256936282804391104203795070535893403138551571534393067020460733739993893273357494331857896930715470481940092910349600816708122828887) (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-429752586582050514164256936282804391104203795070535893403138551571534393067020460733739993893273357494331857896930715470481940092910349600816708122828887 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560) * (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 : Int) = (102152676854294691465840272678316987378856762741274001044891261226237230812065575816843773550032900646016130753441130624740014017753069127092920070410667234751502570841 : Int) * 1082671243228073328938940297851876918306533599434155263235201263970941694878941805412318730248050369920814711063971780307489598707672450365125888112066560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogUp - q11EdgeS003G018082P04LogDown) / q11EdgeS003G018082P04LogDown)) + ((q11EdgeS003G018082P04LogK : Rat) * L2.hi)) = N3.frac (102152676854294691465840272678316987378856762741274001044891261226237230812065575816843773550032900646016130753441130624740014017753069127092920070410667234751502570841) (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1087809603561 : Int) * 103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 ≤ (102152676585316462141462947898960260280226006923198231662815195517138851549797349452628823243675211968622580374511290072534270921514208758396376291464206997178808576679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73563898381428038919857432136103658081723741961134621403709200896118486375265470791419312070727064701527897221984744853454464066552642312903135093080857876637002235904 rfl
  have hInt115 : (102152676585316462141462947898960260280226006923198231662815195517138851549797349452628823243675211968622580374511290072534270921514208758396376291464206997178808576679 : Int) * 1099511627776 < ((1087809603561 : Int)+1) * 103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29687677396395726733651736283913290456725888722206906843666407926793891447509588471077515078478178401577143429715444766324130780904523439996596362919142123362997764095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogK : Rat) * L2.lo))) = N3.frac (1087809603561) 1099511627776 := root129_rdn_cert (1087809603561 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1087809606427 : Int)-1) * 103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 < (102152676854294691465840272678316987378856762741274001044891261226237230812065575816843773550032900646016130753441130624740014017753069127092920070410667234751502570841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2490055668668527390824963178858125733203551577692878733284599232095611767138931436301688971732684406597028556812783189043813394485126029841327819893306527236663279615 rfl
  have hInt119 : (102152676854294691465840272678316987378856762741274001044891261226237230812065575816843773550032900646016130753441130624740014017753069127092920070410667234751502570841 : Int) * 1099511627776 ≤ (1087809606427 : Int) * 103251575777823765653509168420016948538449630683341528247375608822912377822775059262496827149205243103105040651700189619778594847457165752899731456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100761520109155238262684205241158822805246079105648649514091009590816766055636127826195138177472558696508012094887406430734781452972039723058403636106693472763336720384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogUp - q11EdgeS003G018082P04LogDown) / q11EdgeS003G018082P04LogDown)) + ((q11EdgeS003G018082P04LogK : Rat) * L2.hi))) = N3.frac (1087809606427) 1099511627776 := root129_rup_cert (1087809606427 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082P04LogPositive.lo = N3.frac (1087809603561) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G018082P04LogPositive.hi = N3.frac (1087809606427) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1087809603561 : Int) * 1099511627776 = (1087809603561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogK : Rat) * L2.lo))) = q11EdgeS003G018082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1087809606427 : Int) * 1099511627776 = (1087809606427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082P04LogY * q11EdgeS003G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P04LogY) * q11EdgeS003G018082P04LogP6) / ((1 : Rat) - (q11EdgeS003G018082P04LogY ^ 2))))) + ((q11EdgeS003G018082P04LogUp - q11EdgeS003G018082P04LogDown) / q11EdgeS003G018082P04LogDown)) + ((q11EdgeS003G018082P04LogK : Rat) * L2.hi))) = q11EdgeS003G018082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082P04LogValue : QI := ⟨((1087809603561 : Rat) / 1099511627776), ((1087809606427 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P04LogValue_exact : logI q11EdgeS003G018082P04LogArgument = q11EdgeS003G018082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P04LogArgument q11EdgeS003G018082P04LogK q11EdgeS003G018082P04LogPositive q11EdgeS003G018082P04LogValue q11EdgeS003G018082P04LogK_exact q11EdgeS003G018082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P04LogArgument = N3.frac (69569895276183468822286190296484437538842201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (69569895276183468822286190296484437538842201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69569895276183468822286190296484437538842200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P04LogPositive.lo = N3.frac (1087809603561) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082P04LogPositive.hi = N3.frac (1087809606427) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082P04LogValue.lo = N3.frac (1087809603561) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082P04LogValue.hi = N3.frac (1087809606427) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1087809603561 : Int) * 1099511627776 = (1087809603561 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082P04LogPositive.lo = q11EdgeS003G018082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1087809606427 : Int) * 1099511627776 = (1087809606427 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082P04LogPositive.hi = q11EdgeS003G018082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P04AtanMagnitude : Rat := ((8204602193095605909851 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082P04AtanReduced : Rat := ((1501465327350000000000 : Rat) / 8204602193095605909851)
def q11EdgeS003G018082P04AtanRatio : Rat := ((-2198740883695605909851 : Rat) / 34319874099732423639404)
def q11EdgeS003G018082P04AtanDown : Rat := ((-17610358659 : Rat) / 274877906944)
def q11EdgeS003G018082P04AtanUp : Rat := ((-70441434635 : Rat) / 1099511627776)
def q11EdgeS003G018082P04AtanIndex : Nat := 1
theorem q11EdgeS003G018082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P04AtanArgument = q11EdgeS003G018082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P04AtanArgument = N3.frac (8204602193095605909851) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (8204602193095605909851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8204602193095605909851 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P04AtanMagnitude = N3.frac (8204602193095605909851) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8204602193095605909851 : Int) * 1501465327350000000000 = (8204602193095605909851 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P04AtanArgument = q11EdgeS003G018082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P04AtanMagnitude = q11EdgeS003G018082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P04AtanMagnitude = N3.frac (8204602193095605909851) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (8204602193095605909851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6703136865745605909850 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (8204602193095605909851 : Int) = (1501465327350000000000 : Int) * 1 * (8204602193095605909851 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P04AtanMagnitude) = N3.frac (1501465327350000000000) (8204602193095605909851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P04AtanReduced = N3.frac (1501465327350000000000) (8204602193095605909851) := rfl
  have hInt14 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 8204602193095605909851 = (1501465327350000000000 : Int) * 8204602193095605909851 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P04AtanMagnitude) = q11EdgeS003G018082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P04AtanIndex_exact : atIdx q11EdgeS003G018082P04AtanReduced = q11EdgeS003G018082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P04AtanReduced = N3.frac (1501465327350000000000) (8204602193095605909851) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8204602193095605909851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8204602193095605909850 rfl
  have hInt12 : (1 : Int) * 8204602193095605909851 ≤ (1501465327350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807120425704394090149 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8204602193095605909851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8204602193095605909850 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1501465327350000000000 : Int) * 8 < (3 : Int) * 8204602193095605909851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12602083960486817729552 rfl
  have hBridge25 : q11EdgeS003G018082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P04AtanIndex]
theorem q11EdgeS003G018082P04AtanRatio_exact : (q11EdgeS003G018082P04AtanReduced - (q11EdgeS003G018082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P04AtanReduced * ((q11EdgeS003G018082P04AtanIndex : Rat) / 4)) = q11EdgeS003G018082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P04AtanReduced = N3.frac (1501465327350000000000) (8204602193095605909851) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32818408772382423639404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 4 - (1 : Int) * 8204602193095605909851) * (32818408772382423639404 : Int) = (-2198740883695605909851 : Int) * 8204602193095605909851 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P04AtanReduced - ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2198740883695605909851) (32818408772382423639404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (1 : Int) * (8204602193095605909851 : Int) = (375366331837500000000 : Int) * 8204602193095605909851 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P04AtanReduced * ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (375366331837500000000) (8204602193095605909851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8204602193095605909851 + (375366331837500000000 : Int) * 1) * (8204602193095605909851 : Int) = (8579968524933105909851 : Int) * 1 * 8204602193095605909851 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P04AtanReduced * ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8579968524933105909851) (8204602193095605909851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32818408772382423639404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8204602193095605909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34319874099732423639404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8579968524933105909851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2198740883695605909851 : Int) * 8204602193095605909851 * (34319874099732423639404 : Int) = (-2198740883695605909851 : Int) * 32818408772382423639404 * (8579968524933105909851 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P04AtanReduced - ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P04AtanReduced * ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2198740883695605909851) (34319874099732423639404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P04AtanRatio = N3.frac (-2198740883695605909851) (34319874099732423639404) := rfl
  have hInt35 : (34319874099732423639404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34319874099732423639404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2198740883695605909851 : Int) * 34319874099732423639404 = (-2198740883695605909851 : Int) * 34319874099732423639404 := rfl
  have hBridge38 : ((q11EdgeS003G018082P04AtanReduced - ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P04AtanReduced * ((q11EdgeS003G018082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P04AtanDown_exact : rdn q11EdgeS003G018082P04AtanRatio = q11EdgeS003G018082P04AtanDown := by
  have hBridge1 : q11EdgeS003G018082P04AtanRatio = N3.frac (-2198740883695605909851) (34319874099732423639404) := rfl
  have hInt2 : 0 < (34319874099732423639404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-70441434636 : Int) * 34319874099732423639404 ≤ (-2198740883695605909851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22254512446059576375568 rfl
  have hInt4 : (-2198740883695605909851 : Int) * 1099511627776 < ((-70441434636 : Int)+1) * 34319874099732423639404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12065361653672847263835 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P04AtanRatio) = N3.frac (-70441434636) 1099511627776 := root129_rdn_cert (-70441434636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70441434636 : Int) * 274877906944 = (-17610358659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P04AtanRatio) = q11EdgeS003G018082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P04AtanUp_exact : rup q11EdgeS003G018082P04AtanRatio = q11EdgeS003G018082P04AtanUp := by
  have hBridge1 : q11EdgeS003G018082P04AtanRatio = N3.frac (-2198740883695605909851) (34319874099732423639404) := rfl
  have hInt2 : 0 < (34319874099732423639404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-70441434635 : Int)-1) * 34319874099732423639404 < (-2198740883695605909851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22254512446059576375567 rfl
  have hInt4 : (-2198740883695605909851 : Int) * 1099511627776 ≤ (-70441434635 : Int) * 34319874099732423639404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12065361653672847263836 rfl
  have hBridge5 : (rup q11EdgeS003G018082P04AtanRatio) = N3.frac (-70441434635) 1099511627776 := root129_rup_cert (-70441434635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P04AtanUp = N3.frac (-70441434635) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70441434635 : Int) * 1099511627776 = (-70441434635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P04AtanRatio) = q11EdgeS003G018082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P04AtanH0 : Rat := ((946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G018082P04AtanH1 : Rat := ((12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G018082P04AtanH2 : Rat := ((33117586656339782829197661424818837935755979678745055324911552112068437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G018082P04AtanH3 : Rat := ((62599094843515382092110626666078941743534049335 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G018082P04AtanH4 : Rat := ((828345378396170011105967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G018082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P04AtanP1 : Rat := ((310124732098616278281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G018082P04AtanP2 : Rat := ((96177349459238517755190261725995632314961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G018082P04AtanP3 : Rat := ((29826974735001342501506872060084055187319828363614750215662041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G018082P04AtanP4 : Rat := ((9250082549004487603667276916829049869351884508155716738334521730042044599904431521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G018082P04AtanP5 : Rat := ((2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G018082P04AtanP6 : Rat := ((889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G018082P04AtanH6_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 6 0 = q11EdgeS003G018082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P04AtanH5_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 5 1 = q11EdgeS003G018082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-310124732098616278281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH6)) = q11EdgeS003G018082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P04AtanDown ^ 2) 5 0 q11EdgeS003G018082P04AtanH6 q11EdgeS003G018082P04AtanH5 q11EdgeS003G018082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_861efb7fef187575 : q11EdgeS003G018082P04AtanH4 = N3.frac (828345378396170011105967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanH4_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 4 2 = q11EdgeS003G018082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH4 = N3.frac (828345378396170011105967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_861efb7fef187575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-310124732098616278281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-310124732098616278281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH5) = N3.frac (-310124732098616278281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-310124732098616278281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828345378396170011105967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH5)) = N3.frac (828345378396170011105967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828345378396170011105967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828345378396170011105967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH5)) = q11EdgeS003G018082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P04AtanDown ^ 2) 4 1 q11EdgeS003G018082P04AtanH5 q11EdgeS003G018082P04AtanH4 q11EdgeS003G018082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7831de2be6e3312a : q11EdgeS003G018082P04AtanH3 = N3.frac (62599094843515382092110626666078941743534049335) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanH3_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 3 3 = q11EdgeS003G018082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH3 = N3.frac (62599094843515382092110626666078941743534049335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7831de2be6e3312a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P04AtanH4 = N3.frac (828345378396170011105967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_861efb7fef187575
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-310124732098616278281 : Int) * (828345378396170011105967 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-28543376506693239207707998528406322472400303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH4) = N3.frac (-28543376506693239207707998528406322472400303) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-28543376506693239207707998528406322472400303 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62599094843515382092110626666078941743534049335 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH4)) = N3.frac (62599094843515382092110626666078941743534049335) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62599094843515382092110626666078941743534049335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62599094843515382092110626666078941743534049335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH4)) = q11EdgeS003G018082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P04AtanDown ^ 2) 3 2 q11EdgeS003G018082P04AtanH4 q11EdgeS003G018082P04AtanH3 q11EdgeS003G018082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20a5bd056dfd9829 : q11EdgeS003G018082P04AtanH2 = N3.frac (33117586656339782829197661424818837935755979678745055324911552112068437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanH2_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 2 4 = q11EdgeS003G018082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH2 = N3.frac (33117586656339782829197661424818837935755979678745055324911552112068437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_20a5bd056dfd9829
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P04AtanH3 = N3.frac (62599094843515382092110626666078941743534049335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7831de2be6e3312a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-310124732098616278281 : Int) * (62599094843515382092110626666078941743534049335 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-19413527517961079566420232477869410832996449964985994361619142993135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH3) = N3.frac (-19413527517961079566420232477869410832996449964985994361619142993135) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-19413527517961079566420232477869410832996449964985994361619142993135 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33117586656339782829197661424818837935755979678745055324911552112068437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH3)) = N3.frac (33117586656339782829197661424818837935755979678745055324911552112068437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33117586656339782829197661424818837935755979678745055324911552112068437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33117586656339782829197661424818837935755979678745055324911552112068437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH3)) = q11EdgeS003G018082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P04AtanDown ^ 2) 2 3 q11EdgeS003G018082P04AtanH3 q11EdgeS003G018082P04AtanH2 q11EdgeS003G018082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd51995d08b982df : q11EdgeS003G018082P04AtanH1 = N3.frac (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanH1_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 1 5 = q11EdgeS003G018082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH1 = N3.frac (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bd51995d08b982df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P04AtanH2 = N3.frac (33117586656339782829197661424818837935755979678745055324911552112068437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_20a5bd056dfd9829
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-310124732098616278281 : Int) * (33117586656339782829197661424818837935755979678745055324911552112068437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-10270582689550084392539862860773942334402109897151807671072271379233476485079258281708716797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH2) = N3.frac (-10270582689550084392539862860773942334402109897151807671072271379233476485079258281708716797) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-10270582689550084392539862860773942334402109897151807671072271379233476485079258281708716797 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH2)) = N3.frac (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH2)) = q11EdgeS003G018082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P04AtanDown ^ 2) 1 4 q11EdgeS003G018082P04AtanH2 q11EdgeS003G018082P04AtanH1 q11EdgeS003G018082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb5e5678b8c872b1 : q11EdgeS003G018082P04AtanH0 = N3.frac (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanH0_exact : hsum (-q11EdgeS003G018082P04AtanDown ^ 2) 0 6 = q11EdgeS003G018082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge8 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (-310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P04AtanH0 = N3.frac (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb5e5678b8c872b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P04AtanH1 = N3.frac (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bd51995d08b982df
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-310124732098616278281 : Int) * (12517329866151784038236005852019447645073838975290711880905408353885288377086916335244601685769 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1293977857110110127198438628302419585724416595737899489111752802940398965717162865106964152562168555651599140494363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH1) = N3.frac (-1293977857110110127198438628302419585724416595737899489111752802940398965717162865106964152562168555651599140494363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1293977857110110127198438628302419585724416595737899489111752802940398965717162865106964152562168555651599140494363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH1)) = N3.frac (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P04AtanDown ^ 2)) * q11EdgeS003G018082P04AtanH1)) = q11EdgeS003G018082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P04AtanDown ^ 2) 0 5 q11EdgeS003G018082P04AtanH1 q11EdgeS003G018082P04AtanH0 q11EdgeS003G018082P04AtanH1_exact hBridge33
theorem q11EdgeS003G018082P04AtanP0_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea5a6987f419b7ef : q11EdgeS003G018082P04AtanP1 = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanP1_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP1 = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ea5a6987f419b7ef
  have hBridge2 : q11EdgeS003G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge10 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (310124732098616278281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04AtanP0 * (q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310124732098616278281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (310124732098616278281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P04AtanP0 * (q11EdgeS003G018082P04AtanDown ^ 2)) = q11EdgeS003G018082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04AtanDown ^ 2) 0 q11EdgeS003G018082P04AtanP0 q11EdgeS003G018082P04AtanP1 q11EdgeS003G018082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d14e5a39c97b789e : q11EdgeS003G018082P04AtanP2 = N3.frac (96177349459238517755190261725995632314961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanP2_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP2 = N3.frac (96177349459238517755190261725995632314961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d14e5a39c97b789e
  have hBridge2 : q11EdgeS003G018082P04AtanP1 = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ea5a6987f419b7ef
  have hBridge3 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge10 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310124732098616278281 : Int) * (310124732098616278281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (96177349459238517755190261725995632314961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04AtanP1 * (q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (96177349459238517755190261725995632314961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96177349459238517755190261725995632314961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (96177349459238517755190261725995632314961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P04AtanP1 * (q11EdgeS003G018082P04AtanDown ^ 2)) = q11EdgeS003G018082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04AtanDown ^ 2) 1 q11EdgeS003G018082P04AtanP1 q11EdgeS003G018082P04AtanP2 q11EdgeS003G018082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_39d98a4d0c1ed2cf : q11EdgeS003G018082P04AtanP3 = N3.frac (29826974735001342501506872060084055187319828363614750215662041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanP3_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP3 = N3.frac (29826974735001342501506872060084055187319828363614750215662041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_39d98a4d0c1ed2cf
  have hBridge2 : q11EdgeS003G018082P04AtanP2 = N3.frac (96177349459238517755190261725995632314961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d14e5a39c97b789e
  have hBridge3 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge10 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96177349459238517755190261725995632314961 : Int) * (310124732098616278281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (29826974735001342501506872060084055187319828363614750215662041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04AtanP2 * (q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (29826974735001342501506872060084055187319828363614750215662041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29826974735001342501506872060084055187319828363614750215662041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (29826974735001342501506872060084055187319828363614750215662041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P04AtanP2 * (q11EdgeS003G018082P04AtanDown ^ 2)) = q11EdgeS003G018082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04AtanDown ^ 2) 2 q11EdgeS003G018082P04AtanP2 q11EdgeS003G018082P04AtanP3 q11EdgeS003G018082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32b58857341c45f0 : q11EdgeS003G018082P04AtanP4 = N3.frac (9250082549004487603667276916829049869351884508155716738334521730042044599904431521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanP4_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP4 = N3.frac (9250082549004487603667276916829049869351884508155716738334521730042044599904431521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_32b58857341c45f0
  have hBridge2 : q11EdgeS003G018082P04AtanP3 = N3.frac (29826974735001342501506872060084055187319828363614750215662041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_39d98a4d0c1ed2cf
  have hBridge3 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge10 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29826974735001342501506872060084055187319828363614750215662041 : Int) * (310124732098616278281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (9250082549004487603667276916829049869351884508155716738334521730042044599904431521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04AtanP3 * (q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (9250082549004487603667276916829049869351884508155716738334521730042044599904431521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9250082549004487603667276916829049869351884508155716738334521730042044599904431521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (9250082549004487603667276916829049869351884508155716738334521730042044599904431521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P04AtanP3 * (q11EdgeS003G018082P04AtanDown ^ 2)) = q11EdgeS003G018082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04AtanDown ^ 2) 3 q11EdgeS003G018082P04AtanP3 q11EdgeS003G018082P04AtanP4 q11EdgeS003G018082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2a0f8736de5b8492 : q11EdgeS003G018082P04AtanP5 = N3.frac (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanP5_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP5 = N3.frac (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2a0f8736de5b8492
  have hBridge2 : q11EdgeS003G018082P04AtanP4 = N3.frac (9250082549004487603667276916829049869351884508155716738334521730042044599904431521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_32b58857341c45f0
  have hBridge3 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge10 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9250082549004487603667276916829049869351884508155716738334521730042044599904431521 : Int) * (310124732098616278281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04AtanP4 * (q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P04AtanP4 * (q11EdgeS003G018082P04AtanDown ^ 2)) = q11EdgeS003G018082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04AtanDown ^ 2) 4 q11EdgeS003G018082P04AtanP4 q11EdgeS003G018082P04AtanP5 q11EdgeS003G018082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75689e571f266aaf : q11EdgeS003G018082P04AtanP6 = N3.frac (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanP6_exact : (q11EdgeS003G018082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P04AtanP6 = N3.frac (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_75689e571f266aaf
  have hBridge2 : q11EdgeS003G018082P04AtanP5 = N3.frac (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2a0f8736de5b8492
  have hBridge3 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17610358659 : Int) * (-17610358659 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (310124732098616278281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P04AtanDown ^ 2) = (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanDown) := pow_two q11EdgeS003G018082P04AtanDown
  have hBridge10 : (q11EdgeS003G018082P04AtanDown ^ 2) = N3.frac (310124732098616278281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2868679372400102299659484840042462397110889470807575603511964653826072285676276879156866096880044095401 : Int) * (310124732098616278281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P04AtanP5 * (q11EdgeS003G018082P04AtanDown ^ 2)) = N3.frac (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P04AtanP5 * (q11EdgeS003G018082P04AtanDown ^ 2)) = q11EdgeS003G018082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P04AtanDown ^ 2) 5 q11EdgeS003G018082P04AtanP5 q11EdgeS003G018082P04AtanP6 q11EdgeS003G018082P04AtanP5_exact hBridge19
def q11EdgeS003G018082P04AtanSeries : QI := ⟨((-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379 : Rat) / (5005 * 2 ^ 494)), ((-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G018082P04AtanShifted : QI := ⟨((4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549 : Rat) / (477313995361328125 * 2 ^ 494)), ((4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G018082P04AtanPositive : QI := ⟨((33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077 : Rat) / (477313995361328125 * 2 ^ 494)), ((33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G018082P04AtanValue : QI := ⟨((1528097233955 : Rat) / 1099511627776), ((1528097233957 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0881dd567b34aa52 : q11EdgeS003G018082P04AtanSeries.lo = N3.frac (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7d89e7e0f5ca81e : q11EdgeS003G018082P04AtanSeries.hi = N3.frac (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanSeries_exact : atser q11EdgeS003G018082P04AtanRatio = q11EdgeS003G018082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P04AtanRatio q11EdgeS003G018082P04AtanDown q11EdgeS003G018082P04AtanUp q11EdgeS003G018082P04AtanH0 q11EdgeS003G018082P04AtanP6 q11EdgeS003G018082P04AtanSeries
    q11EdgeS003G018082P04AtanDown_exact q11EdgeS003G018082P04AtanUp_exact q11EdgeS003G018082P04AtanH0_exact q11EdgeS003G018082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P04AtanDown = N3.frac (-17610358659) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G018082P04AtanUp = N3.frac (-70441434635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P04AtanH0 = N3.frac (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb5e5678b8c872b1
  have hBridge7 : q11EdgeS003G018082P04AtanP6 = N3.frac (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_75689e571f266aaf
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17610358659 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17610358658 rfl
  have hBridge11 : q11EdgeS003G018082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-17610358659 : Int) * (946816796243632045918265963781403287599006809599836910958394057236722281160934467472048817605606114051257886876263397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-16673783366215684273446620621542815768940236889236452269883966774592853836820694871777948735591597277525910897993447574923704623 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanH0) = N3.frac (-16673783366215684273446620621542815768940236889236452269883966774592853836820694871777948735591597277525910897993447574923704623) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P04AtanDown) = N3.frac (17610358659) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17610358659) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17610358659 : Int) * (889648421842408405742054346532319328050820415025787014077478998580165869422730581803792935249749426896194291919615928285681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) = N3.frac (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) / (13 : Rat)) = N3.frac (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-16673783366215684273446620621542815768940236889236452269883966774592853836820694871777948735591597277525910897993447574923704623 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanH0) - (((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) / (13 : Rat))) = N3.frac (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-16673783366215684273446620621542815768940236889236452269883966774592853836820694871777948735591597277525910897993447574923704623 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (15667027789058141601473972081904016302092826887803342051649087179536872724244846832692532756318451147521682642852982094640065424061779 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-16377860867939235702998778118375131298955883798106185699565886180460768566062195412411980274354283087520708251728852464929524807309689991237893904469549 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanH0) + (((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) / (13 : Rat))) = N3.frac (-16377860867939235702998778118375131298955883798106185699565886180460768566062195412411980274354283087520708251728852464929524807309689991237893904469549) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-70441434635 : Int) * 274877906944 - (-17610358659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G018082P04AtanUp - q11EdgeS003G018082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-16377860867939235702998778118375131298955883798106185699565886180460768566062195412411980274354283087520708251728852464929524807309689991237893904469549 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanH0) + (((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P04AtanUp - q11EdgeS003G018082P04AtanDown)) = N3.frac (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P04AtanSeries.lo = N3.frac (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0881dd567b34aa52
  have hBridge53 : q11EdgeS003G018082P04AtanSeries.hi = N3.frac (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7d89e7e0f5ca81e
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanH0) - (((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) / (13 : Rat))) = q11EdgeS003G018082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P04AtanDown * q11EdgeS003G018082P04AtanH0) + (((-q11EdgeS003G018082P04AtanDown) * q11EdgeS003G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P04AtanUp - q11EdgeS003G018082P04AtanDown)) = q11EdgeS003G018082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_115cbd95c9ec92fb : q11EdgeS003G018082P04AtanShifted.lo = N3.frac (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de9f4c2e93545288 : q11EdgeS003G018082P04AtanShifted.hi = N3.frac (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanShifted_exact : atanS q11EdgeS003G018082P04AtanReduced = q11EdgeS003G018082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P04AtanReduced q11EdgeS003G018082P04AtanRatio q11EdgeS003G018082P04AtanIndex q11EdgeS003G018082P04AtanSeries q11EdgeS003G018082P04AtanShifted
    q11EdgeS003G018082P04AtanIndex_exact q11EdgeS003G018082P04AtanRatio_exact q11EdgeS003G018082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P04AtanSeries.lo = N3.frac (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0881dd567b34aa52
  have hBridge9 : q11EdgeS003G018082P04AtanSeries.hi = N3.frac (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7d89e7e0f5ca81e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-16377860867939247766610175693144164433914386864198738311042589789034148335859323655803977942886344260770930616936236056625159804105902864088270432039379 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P04AtanSeries.lo) = N3.frac (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-16377860867706414722832409319194371896813198185662027298910524459391401625460653035643496651554437570156075506408429014008605625194020187644216057859629 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P04AtanSeries.hi) = N3.frac (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P04AtanShifted.lo = N3.frac (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_115cbd95c9ec92fb
  have hBridge21 : q11EdgeS003G018082P04AtanShifted.hi = N3.frac (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de9f4c2e93545288
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P04AtanSeries.lo) = q11EdgeS003G018082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P04AtanSeries.hi) = q11EdgeS003G018082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1badc95297de4419 : q11EdgeS003G018082P04AtanPositive.lo = N3.frac (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4936d07da82dee29 : q11EdgeS003G018082P04AtanPositive.hi = N3.frac (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P04AtanPositive_exact : atanP q11EdgeS003G018082P04AtanMagnitude = q11EdgeS003G018082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P04AtanMagnitude q11EdgeS003G018082P04AtanReduced q11EdgeS003G018082P04AtanShifted q11EdgeS003G018082P04AtanPositive
    q11EdgeS003G018082P04AtanReduced_exact q11EdgeS003G018082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P04AtanMagnitude = N3.frac (8204602193095605909851) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (8204602193095605909851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6703136865745605909850 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P04AtanShifted.lo = N3.frac (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_115cbd95c9ec92fb
  have hBridge24 : q11EdgeS003G018082P04AtanShifted.hi = N3.frac (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de9f4c2e93545288
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4418761631569283682723953572764351347010762891696084825133118156866677201303674027560705460301836236680568342917945383080835321823741256271581295752905377869838986083 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P04AtanShifted.hi) = N3.frac (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4418761631547078993288972691672656660458911702125071117778243593682256633540460711530034605931163503353220914271318387069488976937799858719058659271488686351317947549 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P04AtanShifted.lo) = N3.frac (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P04AtanPositive.lo = N3.frac (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1badc95297de4419
  have hBridge46 : q11EdgeS003G018082P04AtanPositive.hi = N3.frac (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4936d07da82dee29
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P04AtanShifted.hi) = q11EdgeS003G018082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P04AtanShifted.lo) = q11EdgeS003G018082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P04AtanValue_exact : atanI q11EdgeS003G018082P04AtanArgument = q11EdgeS003G018082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P04AtanArgument q11EdgeS003G018082P04AtanMagnitude q11EdgeS003G018082P04AtanPositive q11EdgeS003G018082P04AtanValue
    q11EdgeS003G018082P04AtanMagnitude_exact q11EdgeS003G018082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P04AtanArgument = N3.frac (8204602193095605909851) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (8204602193095605909851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8204602193095605909851 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P04AtanPositive.lo = N3.frac (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1badc95297de4419
  have hBridge10 : q11EdgeS003G018082P04AtanPositive.hi = N3.frac (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4936d07da82dee29
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1528097233955 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18368220211484500598559131379637045221644415897547816991343806001156080096907527344796428968442725529858132582236961059977696370532927346314886564457516167019733450752 rfl
  have hInt13 : (33929166393193745683962934678052507886582901035772782208401101251619969136643743689632205892577448501963854125290415776366710841476488345136635015083659693049828562077 : Int) * 1099511627776 < ((1528097233955 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6044828998408532398417265706479825653780168015011840211859444909664209829331420981300652353170989025852701465048414170634361626771506822369460827542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P04AtanPositive.lo) = N3.frac (1528097233955) 1099511627776 := root129_rdn_cert (1528097233955 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1528097233957 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18369485360720003264876055985292162649607588241223245907469633346053424663525063190114573981546708626338862922469283760661682823393076037347712003686837324190995972095 rfl
  have hInt17 : (33929166393215950373519980805193667738119634210774380270133098734367187990422973260216978196579315976921686960545111345156611356598856618842217941551598555411771337571 : Int) * 1099511627776 ≤ (1528097233957 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6043563849173029732100341100824708225816995671336411295733617564766865262713885135982507340067005929371971124816091469950375173911358131336635388313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G018082P04AtanPositive.hi) = N3.frac (1528097233957) 1099511627776 := root129_rup_cert (1528097233957 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P04AtanValue.lo = N3.frac (1528097233955) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082P04AtanValue.hi = N3.frac (1528097233957) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1528097233955 : Int) * 1099511627776 = (1528097233955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P04AtanPositive.lo) = q11EdgeS003G018082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1528097233957 : Int) * 1099511627776 = (1528097233957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P04AtanPositive.hi) = q11EdgeS003G018082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P04 : EV := ⟨⟨((-445174510401 : Rat) / 1099511627776), ((-55646813511 : Rat) / 137438953472)⟩, ⟨((1087809603561 : Rat) / 2199023255552), ((1087809606427 : Rat) / 2199023255552)⟩, ⟨((1528097233955 : Rat) / 1099511627776), ((1528097233957 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082P04AtU_exact : edge q11EdgeS003G018082P04U q11EdgeS003G018082Y = q11EdgeS003G018082P04 := by
  refine q11Edge082_exact q11EdgeS003G018082P04U q11EdgeS003G018082Y q11EdgeS003G018082P04LogArgument q11EdgeS003G018082P04AtanArgument q11EdgeS003G018082P04LogValue q11EdgeS003G018082P04AtanValue q11EdgeS003G018082P04
    q11EdgeS003G018082P04LogArgument_exact q11EdgeS003G018082P04AtanArgument_exact q11EdgeS003G018082P04LogValue_exact q11EdgeS003G018082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P04U = N3.frac (8204602193095605909851) (5085978456903348245000) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (5085978456903348245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5085978456903348244999 rfl
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (8204602193095605909851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8204602193095605909851 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P04LogValue.lo = N3.frac (1087809603561) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082P04LogValue.hi = N3.frac (1087809606427) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1087809603561 : Int) * (2199023255552 : Int) = (1087809603561 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) = N3.frac (1087809603561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1087809606427 : Int) * (2199023255552 : Int) = (1087809606427 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) = N3.frac (1087809606427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P04AtanValue.lo = N3.frac (1528097233955) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082P04AtanValue.hi = N3.frac (1528097233957) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1087809603561 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1111213651991 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1111213651991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8204602193095605909851 : Int) * (-1111213651991 : Int) * (11184184903966938186329085706240000 : Int) = (-9117065966123136008500452032663341 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9117065966123136008500452032663341) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1528097233955 : Int) * (8737644456224170458069598208 : Int) = (3584976583754490015889453125 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.lo) = N3.frac (3584976583754490015889453125) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9117065966123136008500452032663341 : Int) * 8737644456224170458069598208 + (3584976583754490015889453125 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (-4528295938917388788161952032663341 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.lo)) = N3.frac (-4528295938917388788161952032663341) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1087809606427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1111213649125 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1111213649125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (89473479231735505490632685649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8204602193095605909851 : Int) * (-1111213649125 : Int) * (89473479231735505490632685649920 : Int) = (-72936527540869968984707563960243 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) - (1 : Rat))) = N3.frac (-72936527540869968984707563960243) (89473479231735505490632685649920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1528097233957 : Int) * (8737644456224170458069598208 : Int) = (3584976583759182095037421875 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.hi) = N3.frac (3584976583759182095037421875) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (89473479231735505490632685649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1688178853428971801710050672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-72936527540869968984707563960243 : Int) * 8737644456224170458069598208 + (3584976583759182095037421875 : Int) * 89473479231735505490632685649920) * (1688178853428971801710050672640 : Int) = (-683516364588225364745742716231 : Int) * 89473479231735505490632685649920 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.hi)) = N3.frac (-683516364588225364745742716231) (1688178853428971801710050672640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-445174510401 : Int) * 11184184903966938186329085706240000 ≤ (-4528295938917388788161952032663341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7228496126681722198057327089680384 rfl
  have hInt80 : (-4528295938917388788161952032663341 : Int) * 1099511627776 < ((-445174510401 : Int)+1) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3955688777285215988271758616559615 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.lo))) = N3.frac (-445174510401) 1099511627776 := root129_rdn_cert (-445174510401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1688178853428971801710050672640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-445174508088 : Int)-1) * 1688178853428971801710050672640 < (-683516364588225364745742716231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560997972600958910533105352703 rfl
  have hInt84 : (-683516364588225364745742716231 : Int) * 1099511627776 ≤ (-445174508088 : Int) * 1688178853428971801710050672640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127180880828012891176945319936 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.hi))) = N3.frac (-445174508088) 1099511627776 := root129_rup_cert (-445174508088 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P04.g.lo = N3.frac (-445174510401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-445174510401 : Int) * 1099511627776 = (-445174510401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.lo))) = q11EdgeS003G018082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P04.g.hi = N3.frac (-55646813511) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-445174508088 : Int) * 137438953472 = (-55646813511 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P04AtanValue.hi))) = q11EdgeS003G018082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P04.l.lo = N3.frac (1087809603561) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087809603561 : Int) * 2199023255552 = (1087809603561 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.lo) = q11EdgeS003G018082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P04.l.hi = N3.frac (1087809606427) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1087809606427 : Int) * 2199023255552 = (1087809606427 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P04LogValue.hi) = q11EdgeS003G018082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P04.a.lo = N3.frac (1528097233955) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1528097233955 : Int) * 1099511627776 = (1528097233955 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082P04AtanValue.lo = q11EdgeS003G018082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P04.a.hi = N3.frac (1528097233957) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1528097233957 : Int) * 1099511627776 = (1528097233957 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082P04AtanValue.hi = q11EdgeS003G018082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P04_exact : edge (q11EdgeS003G018082X - pinnedEdge 4) q11EdgeS003G018082Y = q11EdgeS003G018082P04 := by
  rw [q11EdgeS003G018082P04U_exact]
  exact q11EdgeS003G018082P04AtU_exact

end Li2Lean.P0.Q11Data
end
