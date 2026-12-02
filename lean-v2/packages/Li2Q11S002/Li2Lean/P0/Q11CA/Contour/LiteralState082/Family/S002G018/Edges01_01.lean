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
def q11EdgeS002G018082P01U : Rat := ((79234020850163742223 : Rat) / 39286303598317322500)
def q11EdgeS002G018082P01LogArgument : Rat := ((6323875702659802589822832135615592981729 : Rat) / 1543413650419160601751053403569006250000)
def q11EdgeS002G018082P01AtanArgument : Rat := ((79234020850163742223 : Rat) / 6770941040625000000)
theorem q11EdgeS002G018082P01U_exact : q11EdgeS002G018082X - pinnedEdge 1 = q11EdgeS002G018082P01U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (12 : Int) * 78572607196634645000) * (39286303598317322500 : Int) = (79234020850163742223 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 1) = N3.frac (79234020850163742223) (39286303598317322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P01U = N3.frac (79234020850163742223) (39286303598317322500) := rfl
  have hInt9 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79234020850163742223 : Int) * 39286303598317322500 = (79234020850163742223 : Int) * 39286303598317322500 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 1) = q11EdgeS002G018082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P01LogArgument_exact : q11EdgeS002G018082P01U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P01LogArgument := by
  have hBridge1 : q11EdgeS002G018082P01U = N3.frac (79234020850163742223) (39286303598317322500) := rfl
  have hInt2 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79234020850163742223 : Int) * (79234020850163742223 : Int) * (1543413650419160601751053403569006250000 : Int) = (6278030060084182631922441510615592981729 : Int) * 39286303598317322500 * 39286303598317322500 := rfl
  have hBridge6 : (q11EdgeS002G018082P01U * q11EdgeS002G018082P01U) = N3.frac (6278030060084182631922441510615592981729) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01U ^ 2) = (q11EdgeS002G018082P01U * q11EdgeS002G018082P01U) := pow_two q11EdgeS002G018082P01U
  have hBridge8 : (q11EdgeS002G018082P01U ^ 2) = N3.frac (6278030060084182631922441510615592981729) (1543413650419160601751053403569006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6278030060084182631922441510615592981729 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 1543413650419160601751053403569006250000) * (1543413650419160601751053403569006250000 : Int) = (6323875702659802589822832135615592981729 : Int) * 1543413650419160601751053403569006250000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P01U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (6323875702659802589822832135615592981729) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P01LogArgument = N3.frac (6323875702659802589822832135615592981729) (1543413650419160601751053403569006250000) := rfl
  have hInt23 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6323875702659802589822832135615592981729 : Int) * 1543413650419160601751053403569006250000 = (6323875702659802589822832135615592981729 : Int) * 1543413650419160601751053403569006250000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P01U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P01AtanArgument_exact : q11EdgeS002G018082P01U / q11EdgeS002G018082Y = q11EdgeS002G018082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P01U = N3.frac (79234020850163742223) (39286303598317322500) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79234020850163742223 : Int) * 15714521439326929 * (6770941040625000000 : Int) = (79234020850163742223 : Int) * 39286303598317322500 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P01U / q11EdgeS002G018082Y) = N3.frac (79234020850163742223) (6770941040625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P01AtanArgument = N3.frac (79234020850163742223) (6770941040625000000) := rfl
  have hInt10 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79234020850163742223 : Int) * 6770941040625000000 = (79234020850163742223 : Int) * 6770941040625000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P01U / q11EdgeS002G018082Y) = q11EdgeS002G018082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P01LogK : Int := 2
def q11EdgeS002G018082P01LogDown : Rat := ((1126265610291 : Rat) / 1099511627776)
def q11EdgeS002G018082P01LogUp : Rat := ((281566402573 : Rat) / 274877906944)
def q11EdgeS002G018082P01LogY : Rat := ((26753982515 : Rat) / 2225777238067)
theorem q11EdgeS002G018082P01LogK_exact : logRed q11EdgeS002G018082P01LogArgument = q11EdgeS002G018082P01LogK := by
  have hBridge1 : q11EdgeS002G018082P01LogArgument = N3.frac (6323875702659802589822832135615592981729) (1543413650419160601751053403569006250000) := rfl
  have hInt2 : (1543413650419160601751053403569006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-580051580126327051148691994096237951631 : Int) * 6323875702659802589822832135615592981729 + (2376662985230240627335477107822722252731 : Int) * 1543413650419160601751053403569006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P01LogArgument.num = (6323875702659802589822832135615592981729 : Int) ∧ q11EdgeS002G018082P01LogArgument.den = (1543413650419160601751053403569006250000 : Nat) := N3.canonical hInt2 (-580051580126327051148691994096237951631) (2376662985230240627335477107822722252731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6323875702659802589822832135615592981729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6323875702659802589822832135615592981729 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6323875702659802589822832135615592981729 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1543413650419160601751053403569006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1543413650419160601751053403569006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1543413650419160601751053403569006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6323875702659802589822832135615592981729 : Int) * 1 * (6173654601676642407004213614276025000000 : Int) = (6323875702659802589822832135615592981729 : Int) * 1543413650419160601751053403569006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P01LogArgument / pow2z (2 : Int)) = N3.frac (6323875702659802589822832135615592981729) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6323875702659802589822832135615592981729 : Int) * 3 ≤ (4 : Int) * 6173654601676642407004213614276025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5722991298727161858548358050257321054813 rfl
  have hBridge42 : (q11EdgeS002G018082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt45 : (2 : Int) * 6173654601676642407004213614276025000000 ≤ (6323875702659802589822832135615592981729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6624317904626122955460069178294728945187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6323875702659802589822832135615592981729 : Int) - (Nat.log2 1543413650419160601751053403569006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G018082P01LogDown_exact : rdn (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK) = q11EdgeS002G018082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogArgument = N3.frac (6323875702659802589822832135615592981729) (1543413650419160601751053403569006250000) := rfl
  have hInt10 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6323875702659802589822832135615592981729 : Int) * 1 * (6173654601676642407004213614276025000000 : Int) = (6323875702659802589822832135615592981729 : Int) * 1543413650419160601751053403569006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK) = N3.frac (6323875702659802589822832135615592981729) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6173654601676642407004213614276025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126265610291 : Int) * 6173654601676642407004213614276025000000 ≤ (6323875702659802589822832135615592981729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1391145934550753589984856393760941904704 rfl
  have hInt18 : (6323875702659802589822832135615592981729 : Int) * 1099511627776 < ((1126265610291 : Int)+1) * 6173654601676642407004213614276025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4782508667125888817019357220515083095295 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK)) = N3.frac (1126265610291) 1099511627776 := root129_rdn_cert (1126265610291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P01LogDown = N3.frac (1126265610291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126265610291 : Int) * 1099511627776 = (1126265610291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK)) = q11EdgeS002G018082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P01LogUp_exact : rup (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK) = q11EdgeS002G018082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogArgument = N3.frac (6323875702659802589822832135615592981729) (1543413650419160601751053403569006250000) := rfl
  have hInt10 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6323875702659802589822832135615592981729 : Int) * 1 * (6173654601676642407004213614276025000000 : Int) = (6323875702659802589822832135615592981729 : Int) * 1543413650419160601751053403569006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK) = N3.frac (6323875702659802589822832135615592981729) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6173654601676642407004213614276025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126265610292 : Int)-1) * 6173654601676642407004213614276025000000 < (6323875702659802589822832135615592981729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1391145934550753589984856393760941904703 rfl
  have hInt18 : (6323875702659802589822832135615592981729 : Int) * 1099511627776 ≤ (1126265610292 : Int) * 6173654601676642407004213614276025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4782508667125888817019357220515083095296 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK)) = N3.frac (1126265610292) 1099511627776 := root129_rup_cert (1126265610292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P01LogUp = N3.frac (281566402573) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126265610292 : Int) * 274877906944 = (281566402573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P01LogArgument / pow2z q11EdgeS002G018082P01LogK)) = q11EdgeS002G018082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P01LogY_exact : logCoordinate q11EdgeS002G018082P01LogDown = q11EdgeS002G018082P01LogY := by
  have hBridge1 : q11EdgeS002G018082P01LogDown = N3.frac (1126265610291) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1126265610291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (26753982515 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P01LogDown - (1 : Rat)) = N3.frac (26753982515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1126265610291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2225777238067 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P01LogDown + (1 : Rat)) = N3.frac (2225777238067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26753982515 : Int) * 1099511627776 * (2225777238067 : Int) = (26753982515 : Int) * 1099511627776 * (2225777238067 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P01LogDown - (1 : Rat)) / (q11EdgeS002G018082P01LogDown + (1 : Rat))) = N3.frac (26753982515) (2225777238067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P01LogDown = ((q11EdgeS002G018082P01LogDown - (1 : Rat)) / (q11EdgeS002G018082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P01LogDown = N3.frac (26753982515) (2225777238067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt23 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26753982515 : Int) * 2225777238067 = (26753982515 : Int) * 2225777238067 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P01LogDown = q11EdgeS002G018082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P01LogH0 : Rat := ((2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132 : Rat) / 2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157)
def q11EdgeS002G018082P01LogH1 : Rat := ((139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711 : Rat) / 417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213)
def q11EdgeS002G018082P01LogH2 : Rat := ((84269077135635261986716962556945409888439056698904878252368368193590248784992 : Rat) / 421301901859611285804153093891937658144008428971882132623340095737029942355585)
def q11EdgeS002G018082P01LogH3 : Rat := ((2430025262383979673466619233486268825569502868221279 : Rat) / 17008265309970387752662579139377430222449373843294853)
def q11EdgeS002G018082P01LogH4 : Rat := ((54501369428692507064388404 : Rat) / 490454347036219116595752411)
def q11EdgeS002G018082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P01LogP1 : Rat := ((715775580412925725225 : Rat) / 4954084313497162793896489)
def q11EdgeS002G018082P01LogP2 : Rat := ((512334681515460701110197665552592201300625 : Rat) / 24542951385238654765746867444989076800071246527121)
def q11EdgeS002G018082P01LogP3 : Rat := ((366716654027400332227049390031468037080837748838239766370765625 : Rat) / 121587850464534281617360200257413465553826386427671611146707098336805178169)
def q11EdgeS002G018082P01LogP4 : Rat := ((262486825883548549008358668044680561233635971343597514342685817019520461941625390625 : Rat) / 602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641)
def q11EdgeS002G018082P01LogP5 : Rat := ((187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625 : Rat) / 2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449)
def q11EdgeS002G018082P01LogP6 : Rat := ((134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625 : Rat) / 14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561)
theorem q11EdgeS002G018082P01LogH6_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 6 0 = q11EdgeS002G018082P01LogH6 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P01LogH5_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 5 1 = q11EdgeS002G018082P01LogH5 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (715775580412925725225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4954084313497162793896489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH6)) = q11EdgeS002G018082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 5 0 q11EdgeS002G018082P01LogH6 q11EdgeS002G018082P01LogH5 q11EdgeS002G018082P01LogH6_exact hBridge32
theorem q11EdgeS002G018082P01LogH4_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 4 2 = q11EdgeS002G018082P01LogH4 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH4 = N3.frac (54501369428692507064388404) (490454347036219116595752411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54494927448468790732861379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (715775580412925725225 : Int) * (1 : Int) * (54494927448468790732861379 : Int) = (715775580412925725225 : Int) * 4954084313497162793896489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH5) = N3.frac (715775580412925725225) (54494927448468790732861379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54494927448468790732861379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490454347036219116595752411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54494927448468790732861379 + (715775580412925725225 : Int) * 9) * (490454347036219116595752411 : Int) = (54501369428692507064388404 : Int) * 9 * 54494927448468790732861379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH5)) = N3.frac (54501369428692507064388404) (490454347036219116595752411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490454347036219116595752411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490454347036219116595752411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54501369428692507064388404 : Int) * 490454347036219116595752411 = (54501369428692507064388404 : Int) * 490454347036219116595752411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH5)) = q11EdgeS002G018082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 4 1 q11EdgeS002G018082P01LogH5 q11EdgeS002G018082P01LogH4 q11EdgeS002G018082P01LogH5_exact hBridge32
theorem q11EdgeS002G018082P01LogH3_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 3 3 = q11EdgeS002G018082P01LogH3 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH3 = N3.frac (2430025262383979673466619233486268825569502868221279) (17008265309970387752662579139377430222449373843294853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P01LogH4 = N3.frac (54501369428692507064388404) (490454347036219116595752411) := rfl
  have hInt19 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490454347036219116595752411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2429752187138626821808939877053918603207053406184979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (715775580412925725225 : Int) * (54501369428692507064388404 : Int) * (2429752187138626821808939877053918603207053406184979 : Int) = (39010749336121665382765204621460337492780290900 : Int) * 4954084313497162793896489 * 490454347036219116595752411 := rfl
  have hBridge23 : ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH4) = N3.frac (39010749336121665382765204621460337492780290900) (2429752187138626821808939877053918603207053406184979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2429752187138626821808939877053918603207053406184979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17008265309970387752662579139377430222449373843294853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2429752187138626821808939877053918603207053406184979 + (39010749336121665382765204621460337492780290900 : Int) * 7) * (17008265309970387752662579139377430222449373843294853 : Int) = (2430025262383979673466619233486268825569502868221279 : Int) * 7 * 2429752187138626821808939877053918603207053406184979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH4)) = N3.frac (2430025262383979673466619233486268825569502868221279) (17008265309970387752662579139377430222449373843294853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17008265309970387752662579139377430222449373843294853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17008265309970387752662579139377430222449373843294853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2430025262383979673466619233486268825569502868221279 : Int) * 17008265309970387752662579139377430222449373843294853 = (2430025262383979673466619233486268825569502868221279 : Int) * 17008265309970387752662579139377430222449373843294853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH4)) = q11EdgeS002G018082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 3 2 q11EdgeS002G018082P01LogH4 q11EdgeS002G018082P01LogH3 q11EdgeS002G018082P01LogH4_exact hBridge32
theorem q11EdgeS002G018082P01LogH2_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 2 4 = q11EdgeS002G018082P01LogH2 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH2 = N3.frac (84269077135635261986716962556945409888439056698904878252368368193590248784992) (421301901859611285804153093891937658144008428971882132623340095737029942355585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P01LogH3 = N3.frac (2430025262383979673466619233486268825569502868221279) (17008265309970387752662579139377430222449373843294853) := rfl
  have hInt19 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17008265309970387752662579139377430222449373843294853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84260380371922257160830618778387531628801685794376426524668019147405988471117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (715775580412925725225 : Int) * (2430025262383979673466619233486268825569502868221279 : Int) * (84260380371922257160830618778387531628801685794376426524668019147405988471117 : Int) = (1739352742600965177268755711575651927474180905690345540069809236852062775 : Int) * 4954084313497162793896489 * 17008265309970387752662579139377430222449373843294853 := rfl
  have hBridge23 : ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH3) = N3.frac (1739352742600965177268755711575651927474180905690345540069809236852062775) (84260380371922257160830618778387531628801685794376426524668019147405988471117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84260380371922257160830618778387531628801685794376426524668019147405988471117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421301901859611285804153093891937658144008428971882132623340095737029942355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84260380371922257160830618778387531628801685794376426524668019147405988471117 + (1739352742600965177268755711575651927474180905690345540069809236852062775 : Int) * 5) * (421301901859611285804153093891937658144008428971882132623340095737029942355585 : Int) = (84269077135635261986716962556945409888439056698904878252368368193590248784992 : Int) * 5 * 84260380371922257160830618778387531628801685794376426524668019147405988471117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH3)) = N3.frac (84269077135635261986716962556945409888439056698904878252368368193590248784992) (421301901859611285804153093891937658144008428971882132623340095737029942355585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421301901859611285804153093891937658144008428971882132623340095737029942355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421301901859611285804153093891937658144008428971882132623340095737029942355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84269077135635261986716962556945409888439056698904878252368368193590248784992 : Int) * 421301901859611285804153093891937658144008428971882132623340095737029942355585 = (84269077135635261986716962556945409888439056698904878252368368193590248784992 : Int) * 421301901859611285804153093891937658144008428971882132623340095737029942355585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH3)) = q11EdgeS002G018082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 2 3 q11EdgeS002G018082P01LogH3 q11EdgeS002G018082P01LogH2 q11EdgeS002G018082P01LogH3_exact hBridge32
theorem q11EdgeS002G018082P01LogH1_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 1 5 = q11EdgeS002G018082P01LogH1 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH1 = N3.frac (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711) (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P01LogH2 = N3.frac (84269077135635261986716962556945409888439056698904878252368368193590248784992) (421301901859611285804153093891937658144008428971882132623340095737029942355585) := rfl
  have hInt19 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421301901859611285804153093891937658144008428971882132623340095737029942355585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (715775580412925725225 : Int) * (84269077135635261986716962556945409888439056698904878252368368193590248784992 : Int) * (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) = (12063549519524187621453588483396771974374210968446021685305709286614030323322004154278199339164640 : Int) * 4954084313497162793896489 * 421301901859611285804153093891937658144008428971882132623340095737029942355585 := rfl
  have hBridge23 : ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH2) = N3.frac (12063549519524187621453588483396771974374210968446021685305709286614030323322004154278199339164640) (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 + (12063549519524187621453588483396771974374210968446021685305709286614030323322004154278199339164640 : Int) * 3) * (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) = (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711 : Int) * 3 * 417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH2)) = N3.frac (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711) (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711 : Int) * 417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 = (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711 : Int) * 417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH2)) = q11EdgeS002G018082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 1 4 q11EdgeS002G018082P01LogH2 q11EdgeS002G018082P01LogH1 q11EdgeS002G018082P01LogH2_exact hBridge32
theorem q11EdgeS002G018082P01LogH0_exact : hsum (q11EdgeS002G018082P01LogY ^ 2) 0 6 = q11EdgeS002G018082P01LogH0 := by
  have hBridge1 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt2 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge6 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge8 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P01LogH0 = N3.frac (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132) (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P01LogH1 = N3.frac (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711) (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213) := rfl
  have hInt19 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (715775580412925725225 : Int) * (139156406432800952846457666531243365741532722357916427174308086906428482751254832350249669782093900711 : Int) * (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) = (99604757582615093094195075889041868259472591354508917534929344715031317243218731307961025460099371500466329050138818134975 : Int) * 4954084313497162793896489 * 417433028649844285976508638828279906908675044440843943457868343591425606162794531038286174748264208213 := rfl
  have hBridge23 : ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH1) = N3.frac (99604757582615093094195075889041868259472591354508917534929344715031317243218731307961025460099371500466329050138818134975) (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 + (99604757582615093094195075889041868259472591354508917534929344715031317243218731307961025460099371500466329050138818134975 : Int) * 1) * (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) = (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132 : Int) * 1 * 2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH1)) = N3.frac (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132) (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132 : Int) * 2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 = (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132 : Int) * 2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P01LogY ^ 2) * q11EdgeS002G018082P01LogH1)) = q11EdgeS002G018082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 0 5 q11EdgeS002G018082P01LogH1 q11EdgeS002G018082P01LogH0 q11EdgeS002G018082P01LogH1_exact hBridge32
theorem q11EdgeS002G018082P01LogP0_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P01LogP0 := by
  have hBridge1 : q11EdgeS002G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P01LogP1_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P01LogP1 := by
  have hBridge1 : q11EdgeS002G018082P01LogP1 = N3.frac (715775580412925725225) (4954084313497162793896489) := rfl
  have hBridge2 : q11EdgeS002G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt4 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge8 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge10 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (715775580412925725225 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 1 * 4954084313497162793896489 := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogP0 * (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715775580412925725225 : Int) * 4954084313497162793896489 = (715775580412925725225 : Int) * 4954084313497162793896489 := rfl
  have hBridge19 : (q11EdgeS002G018082P01LogP0 * (q11EdgeS002G018082P01LogY ^ 2)) = q11EdgeS002G018082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 0 q11EdgeS002G018082P01LogP0 q11EdgeS002G018082P01LogP1 q11EdgeS002G018082P01LogP0_exact hBridge19
theorem q11EdgeS002G018082P01LogP2_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P01LogP2 := by
  have hBridge1 : q11EdgeS002G018082P01LogP2 = N3.frac (512334681515460701110197665552592201300625) (24542951385238654765746867444989076800071246527121) := rfl
  have hBridge2 : q11EdgeS002G018082P01LogP1 = N3.frac (715775580412925725225) (4954084313497162793896489) := rfl
  have hBridge3 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt4 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge8 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge10 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge9.trans hBridge8
  have hInt11 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24542951385238654765746867444989076800071246527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (715775580412925725225 : Int) * (715775580412925725225 : Int) * (24542951385238654765746867444989076800071246527121 : Int) = (512334681515460701110197665552592201300625 : Int) * 4954084313497162793896489 * 4954084313497162793896489 := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogP1 * (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (512334681515460701110197665552592201300625) (24542951385238654765746867444989076800071246527121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24542951385238654765746867444989076800071246527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24542951385238654765746867444989076800071246527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (512334681515460701110197665552592201300625 : Int) * 24542951385238654765746867444989076800071246527121 = (512334681515460701110197665552592201300625 : Int) * 24542951385238654765746867444989076800071246527121 := rfl
  have hBridge19 : (q11EdgeS002G018082P01LogP1 * (q11EdgeS002G018082P01LogY ^ 2)) = q11EdgeS002G018082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 1 q11EdgeS002G018082P01LogP1 q11EdgeS002G018082P01LogP2 q11EdgeS002G018082P01LogP1_exact hBridge19
theorem q11EdgeS002G018082P01LogP3_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P01LogP3 := by
  have hBridge1 : q11EdgeS002G018082P01LogP3 = N3.frac (366716654027400332227049390031468037080837748838239766370765625) (121587850464534281617360200257413465553826386427671611146707098336805178169) := rfl
  have hBridge2 : q11EdgeS002G018082P01LogP2 = N3.frac (512334681515460701110197665552592201300625) (24542951385238654765746867444989076800071246527121) := rfl
  have hBridge3 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt4 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge8 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge10 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge9.trans hBridge8
  have hInt11 : (24542951385238654765746867444989076800071246527121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121587850464534281617360200257413465553826386427671611146707098336805178169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512334681515460701110197665552592201300625 : Int) * (715775580412925725225 : Int) * (121587850464534281617360200257413465553826386427671611146707098336805178169 : Int) = (366716654027400332227049390031468037080837748838239766370765625 : Int) * 24542951385238654765746867444989076800071246527121 * 4954084313497162793896489 := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogP2 * (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (366716654027400332227049390031468037080837748838239766370765625) (121587850464534281617360200257413465553826386427671611146707098336805178169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121587850464534281617360200257413465553826386427671611146707098336805178169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121587850464534281617360200257413465553826386427671611146707098336805178169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366716654027400332227049390031468037080837748838239766370765625 : Int) * 121587850464534281617360200257413465553826386427671611146707098336805178169 = (366716654027400332227049390031468037080837748838239766370765625 : Int) * 121587850464534281617360200257413465553826386427671611146707098336805178169 := rfl
  have hBridge19 : (q11EdgeS002G018082P01LogP2 * (q11EdgeS002G018082P01LogY ^ 2)) = q11EdgeS002G018082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 2 q11EdgeS002G018082P01LogP2 q11EdgeS002G018082P01LogP3 q11EdgeS002G018082P01LogP2_exact hBridge19
theorem q11EdgeS002G018082P01LogP4_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P01LogP4 := by
  have hBridge1 : q11EdgeS002G018082P01LogP4 = N3.frac (262486825883548549008358668044680561233635971343597514342685817019520461941625390625) (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641) := rfl
  have hBridge2 : q11EdgeS002G018082P01LogP3 = N3.frac (366716654027400332227049390031468037080837748838239766370765625) (121587850464534281617360200257413465553826386427671611146707098336805178169) := rfl
  have hBridge3 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt4 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge8 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge10 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge9.trans hBridge8
  have hInt11 : (121587850464534281617360200257413465553826386427671611146707098336805178169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366716654027400332227049390031468037080837748838239766370765625 : Int) * (715775580412925725225 : Int) * (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 : Int) = (262486825883548549008358668044680561233635971343597514342685817019520461941625390625 : Int) * 121587850464534281617360200257413465553826386427671611146707098336805178169 * 4954084313497162793896489 := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogP3 * (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (262486825883548549008358668044680561233635971343597514342685817019520461941625390625) (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262486825883548549008358668044680561233635971343597514342685817019520461941625390625 : Int) * 602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 = (262486825883548549008358668044680561233635971343597514342685817019520461941625390625 : Int) * 602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 := rfl
  have hBridge19 : (q11EdgeS002G018082P01LogP3 * (q11EdgeS002G018082P01LogY ^ 2)) = q11EdgeS002G018082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 3 q11EdgeS002G018082P01LogP3 q11EdgeS002G018082P01LogP4 q11EdgeS002G018082P01LogP3_exact hBridge19
theorem q11EdgeS002G018082P01LogP5_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P01LogP5 := by
  have hBridge1 : q11EdgeS002G018082P01LogP5 = N3.frac (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625) (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449) := rfl
  have hBridge2 : q11EdgeS002G018082P01LogP4 = N3.frac (262486825883548549008358668044680561233635971343597514342685817019520461941625390625) (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641) := rfl
  have hBridge3 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt4 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge8 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge10 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge9.trans hBridge8
  have hInt11 : (602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262486825883548549008358668044680561233635971343597514342685817019520461941625390625 : Int) * (715775580412925725225 : Int) * (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 : Int) = (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625 : Int) * 602356462698188002852104817934025839695057784185921996331700351502778652471564979853226803388548641 * 4954084313497162793896489 := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogP4 * (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625) (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625 : Int) * 2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 = (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625 : Int) * 2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 := rfl
  have hBridge19 : (q11EdgeS002G018082P01LogP4 * (q11EdgeS002G018082P01LogY ^ 2)) = q11EdgeS002G018082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 4 q11EdgeS002G018082P01LogP4 q11EdgeS002G018082P01LogP5 q11EdgeS002G018082P01LogP4_exact hBridge19
theorem q11EdgeS002G018082P01LogP6_exact : (q11EdgeS002G018082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P01LogP6 := by
  have hBridge1 : q11EdgeS002G018082P01LogP6 = N3.frac (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625) (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561) := rfl
  have hBridge2 : q11EdgeS002G018082P01LogP5 = N3.frac (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625) (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449) := rfl
  have hBridge3 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hInt4 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge8 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge10 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge9.trans hBridge8
  have hInt11 : (2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187881660147543538064588936463481652220996056348186044245896580705382010135241974846308613539102041015625 : Int) * (715775580412925725225 : Int) * (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 : Int) = (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625 : Int) * 2984124702986732060371049143983558743071655844585837724753167124859958623882271643792946078938743851074320783318910895621449 * 4954084313497162793896489 := rfl
  have hBridge15 : (q11EdgeS002G018082P01LogP5 * (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625) (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625 : Int) * 14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 = (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625 : Int) * 14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 := rfl
  have hBridge19 : (q11EdgeS002G018082P01LogP5 * (q11EdgeS002G018082P01LogY ^ 2)) = q11EdgeS002G018082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01LogY ^ 2) 5 q11EdgeS002G018082P01LogP5 q11EdgeS002G018082P01LogP6 q11EdgeS002G018082P01LogP5_exact hBridge19
def q11EdgeS002G018082P01LogPositive : QI := ⟨((387670110161 : Rat) / 274877906944), ((775340220323 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082P01LogPositive_exact : logPos q11EdgeS002G018082P01LogArgument q11EdgeS002G018082P01LogK = q11EdgeS002G018082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P01LogArgument q11EdgeS002G018082P01LogK q11EdgeS002G018082P01LogDown q11EdgeS002G018082P01LogUp q11EdgeS002G018082P01LogY q11EdgeS002G018082P01LogH0 q11EdgeS002G018082P01LogP6 q11EdgeS002G018082P01LogPositive
    q11EdgeS002G018082P01LogDown_exact q11EdgeS002G018082P01LogUp_exact q11EdgeS002G018082P01LogY_exact q11EdgeS002G018082P01LogH0_exact q11EdgeS002G018082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01LogDown = N3.frac (1126265610291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P01LogUp = N3.frac (281566402573) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G018082P01LogY = N3.frac (26753982515) (2225777238067) := rfl
  have hBridge7 : q11EdgeS002G018082P01LogH0 = N3.frac (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132) (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157) := rfl
  have hBridge8 : q11EdgeS002G018082P01LogP6 = N3.frac (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625) (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1126265610291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126265610290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2225777238067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225777238066 rfl
  have hInt15 : (0 : Int) * 2225777238067 ≤ (26753982515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26753982515 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G018082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26753982515 : Int) * (2068098023927387932930231251856495250816916972889340052171479746872666357667657467879819593730009588166004769169055389483799132 : Int) * (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) = (55329858371459388387237399627075235229536336158888132785684956929507941664469244076665867532007080152575642511755518969316076853300176980 : Int) * 2225777238067 * 2067998419169805317837137056780606208948657500297985543253944817527951326350414249148511632704549488794504302840005250665664157 := rfl
  have hBridge21 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0) = N3.frac (55329858371459388387237399627075235229536336158888132785684956929507941664469244076665867532007080152575642511755518969316076853300176980) (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (55329858371459388387237399627075235229536336158888132785684956929507941664469244076665867532007080152575642511755518969316076853300176980 : Int) * (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) = (110659716742918776774474799254150470459072672317776265571369913859015883328938488153331735064014160305151285023511037938632153706600353960 : Int) * 1 * 4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) = N3.frac (110659716742918776774474799254150470459072672317776265571369913859015883328938488153331735064014160305151285023511037938632153706600353960) (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32905012352673034664230486577635318448765846836656285041804661676933389834317515580556125058995594312931869916041295112758860086513220158537914747237655617419587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26753982515 : Int) * (134481104341052032306334619416314507918536348382171576307451975107872401244236311581725051509219808246940737619154648681640625 : Int) * (32905012352673034664230486577635318448765846836656285041804661676933389834317515580556125058995594312931869916041295112758860086513220158537914747237655617419587 : Int) = (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * 2225777238067 * 14783605380585949322090797647493614545798394341423215067009911738275996219821627915231684110103686610508379596043489451761545192531615165451834192561 := rfl
  have hBridge31 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) = N3.frac (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875) (32905012352673034664230486577635318448765846836656285041804661676933389834317515580556125058995594312931869916041295112758860086513220158537914747237655617419587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2225777238067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (26753982515 : Int) * (26753982515 : Int) * (4954084313497162793896489 : Int) = (715775580412925725225 : Int) * 2225777238067 * 2225777238067 := rfl
  have hBridge36 : (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) = N3.frac (715775580412925725225) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G018082P01LogY ^ 2) = (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogY) := pow_two q11EdgeS002G018082P01LogY
  have hBridge38 : (q11EdgeS002G018082P01LogY ^ 2) = N3.frac (715775580412925725225) (4954084313497162793896489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4954084313497162793896489 - (715775580412925725225 : Int) * 1) * (4954084313497162793896489 : Int) = (4953368537916749868171264 : Int) * 1 * 4954084313497162793896489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2)) = N3.frac (4953368537916749868171264) (4954084313497162793896489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32905012352673034664230486577635318448765846836656285041804661676933389834317515580556125058995594312931869916041295112758860086513220158537914747237655617419587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4954084313497162793896489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32900258173530168423100152592881748765503942557004318476041154342569026758389294967105563043384697072242724442842042392925877222562493140486217831727319494950912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4953368537916749868171264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * 4954084313497162793896489 * (32900258173530168423100152592881748765503942557004318476041154342569026758389294967105563043384697072242724442842042392925877222562493140486217831727319494950912 : Int) = (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * 32905012352673034664230486577635318448765846836656285041804661676933389834317515580556125058995594312931869916041295112758860086513220158537914747237655617419587 * (4953368537916749868171264 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))) = N3.frac (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875) (32900258173530168423100152592881748765503942557004318476041154342569026758389294967105563043384697072242724442842042392925877222562493140486217831727319494950912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32900258173530168423100152592881748765503942557004318476041154342569026758389294967105563043384697072242724442842042392925877222562493140486217831727319494950912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * (16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 : Int) = (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * 1 * 32900258173530168423100152592881748765503942557004318476041154342569026758389294967105563043384697072242724442842042392925877222562493140486217831727319494950912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2)))) = N3.frac (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875) (16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G018082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G018082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G018082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G018082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((281566402573 : Int) * 1099511627776 - (1126265610291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G018082P01LogUp - q11EdgeS002G018082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126265610291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1126265610291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1126265610291 : Int) = (1 : Int) * 1099511627776 * (1126265610291 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G018082P01LogUp - q11EdgeS002G018082P01LogDown) / q11EdgeS002G018082P01LogDown) = N3.frac (1) (1126265610291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((110659716742918776774474799254150470459072672317776265571369913859015883328938488153331735064014160305151285023511037938632153706600353960 : Int) * 16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 - (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * 4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519) * (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) = (91356393221525544526190838816565381764834640246112769248938400763626998641226017942994642972543867489464962992121087237948228498121963552562960705768294975231115 : Int) * 4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 * 16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) = N3.frac (91356393221525544526190838816565381764834640246112769248938400763626998641226017942994642972543867489464962992121087237948228498121963552562960705768294975231115) (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G018082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((91356393221525544526190838816565381764834640246112769248938400763626998641226017942994642972543867489464962992121087237948228498121963552562960705768294975231115 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336) * (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 : Int) = (2555488104214597066220931069680570757433508371085531438615605174993782901639082821774348600424452552527248232721051075379235235508200530132859774809810925636074580711129817998087 : Int) * 3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogK : Rat) * L2.lo)) = N3.frac (2555488104214597066220931069680570757433508371085531438615605174993782901639082821774348600424452552527248232721051075379235235508200530132859774809810925636074580711129817998087) (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((110659716742918776774474799254150470459072672317776265571369913859015883328938488153331735064014160305151285023511037938632153706600353960 : Int) * 16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 + (3597905114138396669028891531603257850593350509008566890259558406238233461739362524585564021615141111130305296504066199909581082763671875 : Int) * 4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519) * (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) = (91356393221525544526192501048728113704095731594000369954065374891562160599129317858978325036403191074951321522699073433141570699168948431147318932228531791637365 : Int) * 4602903809746691427417632008363675042523694390820794491947659859959791793737034386491095828344952910594548552503574231022399980597657864519 * 16450129086765084211550076296440874382751971278502159238020577171284513379194647483552781521692348536121362221421021196462938611281246570243108915863659747475456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) = N3.frac (91356393221525544526192501048728113704095731594000369954065374891562160599129317858978325036403191074951321522699073433141570699168948431147318932228531791637365) (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126265610291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((91356393221525544526192501048728113704095731594000369954065374891562160599129317858978325036403191074951321522699073433141570699168948431147318932228531791637365 : Int) * 1126265610291 + (1 : Int) * 3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336) * (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) = (91356393224899508699759792052455010721215267855463525446532396534596124877274895779672894049993664594387029692540327483084950367708606084070706676195474301823861 : Int) * 3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 * 1126265610291 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogUp - q11EdgeS002G018082P01LogDown) / q11EdgeS002G018082P01LogDown)) = N3.frac (91356393224899508699759792052455010721215267855463525446532396534596124877274895779672894049993664594387029692540327483084950367708606084070706676195474301823861) (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G018082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((91356393224899508699759792052455010721215267855463525446532396534596124877274895779672894049993664594387029692540327483084950367708606084070706676195474301823861 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336) * (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 : Int) = (2555488104216205897712958787687646590688378195904288705691346659875010930796728230638280111473073598709081238513402371455449449459255653616648085627929552822871275618856587828473 : Int) * 3799979819042734452868067624477841982415705365333998783982753326566722590593963568700692531510932511844034673148255896382938819205967957726158159564505401666830336 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogUp - q11EdgeS002G018082P01LogDown) / q11EdgeS002G018082P01LogDown)) + ((q11EdgeS002G018082P01LogK : Rat) * L2.hi)) = N3.frac (2555488104216205897712958787687646590688378195904288705691346659875010930796728230638280111473073598709081238513402371455449449459255653616648085627929552822871275618856587828473) (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550680440644 : Int) * 1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 ≤ (2555488104214597066220931069680570757433508371085531438615605174993782901639082821774348600424452552527248232721051075379235235508200530132859774809810925636074580711129817998087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233454482991078443575899053063443698859192487201441032794848668637358208839855359362541665018714357912046283317535173744195894719578483762463775664004182839037827127259024064512 rfl
  have hInt114 : (2555488104214597066220931069680570757433508371085531438615605174993782901639082821774348600424452552527248232721051075379235235508200530132859774809810925636074580711129817998087 : Int) * 1099511627776 < ((1550680440644 : Int)+1) * 1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578517095150484234221450697683207942231060086447964820468411851614260458092233286906633164231112317428622715948257623527026610471255541489953864814370966728962172872740975935487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogK : Rat) * L2.lo))) = N3.frac (1550680440644) 1099511627776 := root129_rdn_cert (1550680440644 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550680440646 : Int)-1) * 1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 < (2555488104216205897712958787687646590688378195904288705691346659875010930796728230638280111473073598709081238513402371455449449459255653616648085627929552822871275618856587828473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190411837466202758649205410250265423224706813429726703461912513344833157302161321142022003328165560722387483233354513465920603893514033141088187206950666442548643185457310466047 rfl
  have hInt118 : (2555488104216205897712958787687646590688378195904288705691346659875010930796728230638280111473073598709081238513402371455449449459255653616648085627929552822871275618856587828473 : Int) * 1099511627776 ≤ (1550680440646 : Int) * 1811971578141562677797349750746651641090252573649405853263260520251618666932088646269174829249826675340668999265792797271222505190834025252417640478375149568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1621559740675359919148144340496386217865545760219679149801348006906785509629927325127152825921661114618281516032438283805301901297319992111329453271424483125451356814542689533952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogUp - q11EdgeS002G018082P01LogDown) / q11EdgeS002G018082P01LogDown)) + ((q11EdgeS002G018082P01LogK : Rat) * L2.hi))) = N3.frac (1550680440646) 1099511627776 := root129_rup_cert (1550680440646 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G018082P01LogPositive.lo = N3.frac (387670110161) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G018082P01LogPositive.hi = N3.frac (775340220323) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550680440644 : Int) * 274877906944 = (387670110161 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogK : Rat) * L2.lo))) = q11EdgeS002G018082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550680440646 : Int) * 549755813888 = (775340220323 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P01LogY * q11EdgeS002G018082P01LogP6) / ((1 : Rat) - (q11EdgeS002G018082P01LogY ^ 2))))) + ((q11EdgeS002G018082P01LogUp - q11EdgeS002G018082P01LogDown) / q11EdgeS002G018082P01LogDown)) + ((q11EdgeS002G018082P01LogK : Rat) * L2.hi))) = q11EdgeS002G018082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G018082P01LogValue : QI := ⟨((387670110161 : Rat) / 274877906944), ((775340220323 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082P01LogValue_exact : logI q11EdgeS002G018082P01LogArgument = q11EdgeS002G018082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P01LogArgument q11EdgeS002G018082P01LogK q11EdgeS002G018082P01LogPositive q11EdgeS002G018082P01LogValue q11EdgeS002G018082P01LogK_exact q11EdgeS002G018082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01LogArgument = N3.frac (6323875702659802589822832135615592981729) (1543413650419160601751053403569006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1543413650419160601751053403569006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543413650419160601751053403569006249999 rfl
  have hInt7 : (0 : Int) * 1543413650419160601751053403569006250000 < (6323875702659802589822832135615592981729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6323875702659802589822832135615592981728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P01LogPositive.lo = N3.frac (387670110161) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G018082P01LogPositive.hi = N3.frac (775340220323) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G018082P01LogValue.lo = N3.frac (387670110161) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G018082P01LogValue.hi = N3.frac (775340220323) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (387670110161 : Int) * 274877906944 = (387670110161 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G018082P01LogPositive.lo = q11EdgeS002G018082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (775340220323 : Int) * 549755813888 = (775340220323 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G018082P01LogPositive.hi = q11EdgeS002G018082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P01AtanMagnitude : Rat := ((79234020850163742223 : Rat) / 6770941040625000000)
def q11EdgeS002G018082P01AtanReduced : Rat := ((6770941040625000000 : Rat) / 79234020850163742223)
def q11EdgeS002G018082P01AtanRatio : Rat := ((6770941040625000000 : Rat) / 79234020850163742223)
def q11EdgeS002G018082P01AtanDown : Rat := ((23489683867 : Rat) / 274877906944)
def q11EdgeS002G018082P01AtanUp : Rat := ((93958735469 : Rat) / 1099511627776)
def q11EdgeS002G018082P01AtanIndex : Nat := 0
theorem q11EdgeS002G018082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P01AtanArgument = q11EdgeS002G018082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P01AtanArgument = N3.frac (79234020850163742223) (6770941040625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt5 : (0 : Int) * 6770941040625000000 ≤ (79234020850163742223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79234020850163742223 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P01AtanMagnitude = N3.frac (79234020850163742223) (6770941040625000000) := rfl
  have hInt8 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79234020850163742223 : Int) * 6770941040625000000 = (79234020850163742223 : Int) * 6770941040625000000 := rfl
  have hBridge11 : q11EdgeS002G018082P01AtanArgument = q11EdgeS002G018082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P01AtanMagnitude = q11EdgeS002G018082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P01AtanMagnitude = N3.frac (79234020850163742223) (6770941040625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt5 : (1 : Int) * 6770941040625000000 < (79234020850163742223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72463079809538742222 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6770941040625000000 * (79234020850163742223 : Int) = (6770941040625000000 : Int) * 1 * (79234020850163742223 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P01AtanMagnitude) = N3.frac (6770941040625000000) (79234020850163742223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P01AtanReduced = N3.frac (6770941040625000000) (79234020850163742223) := rfl
  have hInt14 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6770941040625000000 : Int) * 79234020850163742223 = (6770941040625000000 : Int) * 79234020850163742223 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P01AtanMagnitude) = q11EdgeS002G018082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P01AtanIndex_exact : atIdx q11EdgeS002G018082P01AtanReduced = q11EdgeS002G018082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P01AtanReduced = N3.frac (6770941040625000000) (79234020850163742223) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79234020850163742223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79234020850163742222 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6770941040625000000 : Int) * 8 < (1 : Int) * 79234020850163742223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066492525163742222 rfl
  have hBridge13 : q11EdgeS002G018082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P01AtanIndex]
theorem q11EdgeS002G018082P01AtanRatio_exact : (q11EdgeS002G018082P01AtanReduced - (q11EdgeS002G018082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P01AtanReduced * ((q11EdgeS002G018082P01AtanIndex : Rat) / 4)) = q11EdgeS002G018082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P01AtanReduced = N3.frac (6770941040625000000) (79234020850163742223) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6770941040625000000 : Int) * 1 - (0 : Int) * 79234020850163742223) * (79234020850163742223 : Int) = (6770941040625000000 : Int) * 79234020850163742223 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P01AtanReduced - ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6770941040625000000) (79234020850163742223) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6770941040625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79234020850163742223 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P01AtanReduced * ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P01AtanReduced * ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6770941040625000000 : Int) * 1 * (79234020850163742223 : Int) = (6770941040625000000 : Int) * 79234020850163742223 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P01AtanReduced - ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P01AtanReduced * ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6770941040625000000) (79234020850163742223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P01AtanRatio = N3.frac (6770941040625000000) (79234020850163742223) := rfl
  have hInt35 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79234020850163742223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6770941040625000000 : Int) * 79234020850163742223 = (6770941040625000000 : Int) * 79234020850163742223 := rfl
  have hBridge38 : ((q11EdgeS002G018082P01AtanReduced - ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P01AtanReduced * ((q11EdgeS002G018082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P01AtanDown_exact : rdn q11EdgeS002G018082P01AtanRatio = q11EdgeS002G018082P01AtanDown := by
  have hBridge1 : q11EdgeS002G018082P01AtanRatio = N3.frac (6770941040625000000) (79234020850163742223) := rfl
  have hInt2 : 0 < (79234020850163742223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93958735468 : Int) * 79234020850163742223 ≤ (6770941040625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26385574384200734636 rfl
  have hInt4 : (6770941040625000000 : Int) * 1099511627776 < ((93958735468 : Int)+1) * 79234020850163742223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52848446465963007586 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P01AtanRatio) = N3.frac (93958735468) 1099511627776 := root129_rdn_cert (93958735468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93958735468 : Int) * 274877906944 = (23489683867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P01AtanRatio) = q11EdgeS002G018082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P01AtanUp_exact : rup q11EdgeS002G018082P01AtanRatio = q11EdgeS002G018082P01AtanUp := by
  have hBridge1 : q11EdgeS002G018082P01AtanRatio = N3.frac (6770941040625000000) (79234020850163742223) := rfl
  have hInt2 : 0 < (79234020850163742223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93958735469 : Int)-1) * 79234020850163742223 < (6770941040625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26385574384200734635 rfl
  have hInt4 : (6770941040625000000 : Int) * 1099511627776 ≤ (93958735469 : Int) * 79234020850163742223 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52848446465963007587 rfl
  have hBridge5 : (rup q11EdgeS002G018082P01AtanRatio) = N3.frac (93958735469) 1099511627776 := root129_rup_cert (93958735469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P01AtanUp = N3.frac (93958735469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93958735469 : Int) * 1099511627776 = (93958735469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P01AtanRatio) = q11EdgeS002G018082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P01AtanH0 : Rat := ((8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G018082P01AtanH1 : Rat := ((37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G018082P01AtanH2 : Rat := ((297381430723907714935259765247739712090192061510198510759951855688043053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G018082P01AtanH3 : Rat := ((561999120675459305259757111760499092097543114319 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G018082P01AtanH4 : Rat := ((826170613751513156947295 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G018082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P01AtanP1 : Rat := ((551765248171600073689 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G018082P01AtanP2 : Rat := ((304444889089867418461105305034070230068721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G018082P01AtanP3 : Rat := ((167982109783245955836372228137405278267520173743201707133981769 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G018082P01AtanP4 : Rat := ((92686690492941673484291663717680715414599143978384790320432315906745580556382575841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G018082P01AtanP5 : Rat := ((51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G018082P01AtanP6 : Rat := ((28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G018082P01AtanH6_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 6 0 = q11EdgeS002G018082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P01AtanH5_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 5 1 = q11EdgeS002G018082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-551765248171600073689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH6)) = q11EdgeS002G018082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P01AtanDown ^ 2) 5 0 q11EdgeS002G018082P01AtanH6 q11EdgeS002G018082P01AtanH5 q11EdgeS002G018082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8315563af3741b5f : q11EdgeS002G018082P01AtanH4 = N3.frac (826170613751513156947295) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanH4_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 4 2 = q11EdgeS002G018082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH4 = N3.frac (826170613751513156947295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8315563af3741b5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-551765248171600073689 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-551765248171600073689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH5) = N3.frac (-551765248171600073689) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-551765248171600073689 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826170613751513156947295 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH5)) = N3.frac (826170613751513156947295) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826170613751513156947295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826170613751513156947295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH5)) = q11EdgeS002G018082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P01AtanDown ^ 2) 4 1 q11EdgeS002G018082P01AtanH5 q11EdgeS002G018082P01AtanH4 q11EdgeS002G018082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed95b633f8b90694 : q11EdgeS002G018082P01AtanH3 = N3.frac (561999120675459305259757111760499092097543114319) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanH3_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 3 3 = q11EdgeS002G018082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH3 = N3.frac (561999120675459305259757111760499092097543114319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ed95b633f8b90694
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P01AtanH4 = N3.frac (826170613751513156947295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8315563af3741b5f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-551765248171600073689 : Int) * (826170613751513156947295 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-455852233728686805617733163071568844289221255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH4) = N3.frac (-455852233728686805617733163071568844289221255) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-455852233728686805617733163071568844289221255 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561999120675459305259757111760499092097543114319 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH4)) = N3.frac (561999120675459305259757111760499092097543114319) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561999120675459305259757111760499092097543114319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561999120675459305259757111760499092097543114319 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH4)) = q11EdgeS002G018082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P01AtanDown ^ 2) 3 2 q11EdgeS002G018082P01AtanH4 q11EdgeS002G018082P01AtanH3 q11EdgeS002G018082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f89310038d81852 : q11EdgeS002G018082P01AtanH2 = N3.frac (297381430723907714935259765247739712090192061510198510759951855688043053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanH2_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 2 4 = q11EdgeS002G018082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH2 = N3.frac (297381430723907714935259765247739712090192061510198510759951855688043053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6f89310038d81852
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P01AtanH3 = N3.frac (561999120675459305259757111760499092097543114319) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ed95b633f8b90694
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-551765248171600073689 : Int) * (561999120675459305259757111760499092097543114319 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-310091584291715821601619607426790563819319169386271382104994951052791 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH3) = N3.frac (-310091584291715821601619607426790563819319169386271382104994951052791) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-310091584291715821601619607426790563819319169386271382104994951052791 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297381430723907714935259765247739712090192061510198510759951855688043053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH3)) = N3.frac (297381430723907714935259765247739712090192061510198510759951855688043053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297381430723907714935259765247739712090192061510198510759951855688043053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297381430723907714935259765247739712090192061510198510759951855688043053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH3)) = q11EdgeS002G018082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P01AtanDown ^ 2) 2 3 q11EdgeS002G018082P01AtanH3 q11EdgeS002G018082P01AtanH2 q11EdgeS002G018082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7343f9917884370 : q11EdgeS002G018082P01AtanH1 = N3.frac (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanH1_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 1 5 = q11EdgeS002G018082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH1 = N3.frac (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c7343f9917884370
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P01AtanH2 = N3.frac (297381430723907714935259765247739712090192061510198510759951855688043053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6f89310038d81852
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-551765248171600073689 : Int) * (297381430723907714935259765247739712090192061510198510759951855688043053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-164084738925002435286329720813267065261762397122174537788008389193199083599382625691004532517 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH2) = N3.frac (-164084738925002435286329720813267065261762397122174537788008389193199083599382625691004532517) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-164084738925002435286329720813267065261762397122174537788008389193199083599382625691004532517 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH2)) = N3.frac (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH2)) = q11EdgeS002G018082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P01AtanDown ^ 2) 1 4 q11EdgeS002G018082P01AtanH2 q11EdgeS002G018082P01AtanH1 q11EdgeS002G018082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c774684955b3818 : q11EdgeS002G018082P01AtanH0 = N3.frac (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanH0_exact : hsum (-q11EdgeS002G018082P01AtanDown ^ 2) 0 6 = q11EdgeS002G018082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge8 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (-551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P01AtanH0 = N3.frac (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7c774684955b3818
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P01AtanH1 = N3.frac (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c7343f9917884370
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-551765248171600073689 : Int) * (37480340103736300438954546600992041350969373517824327373967867114875767336027079704578178975963 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-20680349158894034661992195325572773984895690195795852021171388675000218110584122470855011759865702596760681359737507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH1) = N3.frac (-20680349158894034661992195325572773984895690195795852021171388675000218110584122470855011759865702596760681359737507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-20680349158894034661992195325572773984895690195795852021171388675000218110584122470855011759865702596760681359737507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH1)) = N3.frac (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P01AtanDown ^ 2)) * q11EdgeS002G018082P01AtanH1)) = q11EdgeS002G018082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P01AtanDown ^ 2) 0 5 q11EdgeS002G018082P01AtanH1 q11EdgeS002G018082P01AtanH0 q11EdgeS002G018082P01AtanH1_exact hBridge33
theorem q11EdgeS002G018082P01AtanP0_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4c2436d5e22b019 : q11EdgeS002G018082P01AtanP1 = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanP1_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP1 = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d4c2436d5e22b019
  have hBridge2 : q11EdgeS002G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge10 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (551765248171600073689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01AtanP0 * (q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551765248171600073689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (551765248171600073689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P01AtanP0 * (q11EdgeS002G018082P01AtanDown ^ 2)) = q11EdgeS002G018082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01AtanDown ^ 2) 0 q11EdgeS002G018082P01AtanP0 q11EdgeS002G018082P01AtanP1 q11EdgeS002G018082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d518449629e47be0 : q11EdgeS002G018082P01AtanP2 = N3.frac (304444889089867418461105305034070230068721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanP2_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP2 = N3.frac (304444889089867418461105305034070230068721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d518449629e47be0
  have hBridge2 : q11EdgeS002G018082P01AtanP1 = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d4c2436d5e22b019
  have hBridge3 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge10 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551765248171600073689 : Int) * (551765248171600073689 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (304444889089867418461105305034070230068721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01AtanP1 * (q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (304444889089867418461105305034070230068721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304444889089867418461105305034070230068721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (304444889089867418461105305034070230068721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P01AtanP1 * (q11EdgeS002G018082P01AtanDown ^ 2)) = q11EdgeS002G018082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01AtanDown ^ 2) 1 q11EdgeS002G018082P01AtanP1 q11EdgeS002G018082P01AtanP2 q11EdgeS002G018082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4f4fe9ec3133388 : q11EdgeS002G018082P01AtanP3 = N3.frac (167982109783245955836372228137405278267520173743201707133981769) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanP3_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP3 = N3.frac (167982109783245955836372228137405278267520173743201707133981769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4f4fe9ec3133388
  have hBridge2 : q11EdgeS002G018082P01AtanP2 = N3.frac (304444889089867418461105305034070230068721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d518449629e47be0
  have hBridge3 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge10 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304444889089867418461105305034070230068721 : Int) * (551765248171600073689 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (167982109783245955836372228137405278267520173743201707133981769 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01AtanP2 * (q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (167982109783245955836372228137405278267520173743201707133981769) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167982109783245955836372228137405278267520173743201707133981769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (167982109783245955836372228137405278267520173743201707133981769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P01AtanP2 * (q11EdgeS002G018082P01AtanDown ^ 2)) = q11EdgeS002G018082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01AtanDown ^ 2) 2 q11EdgeS002G018082P01AtanP2 q11EdgeS002G018082P01AtanP3 q11EdgeS002G018082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7819ad540354eb78 : q11EdgeS002G018082P01AtanP4 = N3.frac (92686690492941673484291663717680715414599143978384790320432315906745580556382575841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanP4_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP4 = N3.frac (92686690492941673484291663717680715414599143978384790320432315906745580556382575841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7819ad540354eb78
  have hBridge2 : q11EdgeS002G018082P01AtanP3 = N3.frac (167982109783245955836372228137405278267520173743201707133981769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4f4fe9ec3133388
  have hBridge3 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge10 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167982109783245955836372228137405278267520173743201707133981769 : Int) * (551765248171600073689 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (92686690492941673484291663717680715414599143978384790320432315906745580556382575841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01AtanP3 * (q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (92686690492941673484291663717680715414599143978384790320432315906745580556382575841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92686690492941673484291663717680715414599143978384790320432315906745580556382575841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (92686690492941673484291663717680715414599143978384790320432315906745580556382575841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P01AtanP3 * (q11EdgeS002G018082P01AtanDown ^ 2)) = q11EdgeS002G018082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01AtanDown ^ 2) 3 q11EdgeS002G018082P01AtanP3 q11EdgeS002G018082P01AtanP4 q11EdgeS002G018082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eabedd3a27411ea9 : q11EdgeS002G018082P01AtanP5 = N3.frac (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanP5_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP5 = N3.frac (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eabedd3a27411ea9
  have hBridge2 : q11EdgeS002G018082P01AtanP4 = N3.frac (92686690492941673484291663717680715414599143978384790320432315906745580556382575841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7819ad540354eb78
  have hBridge3 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge10 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92686690492941673484291663717680715414599143978384790320432315906745580556382575841 : Int) * (551765248171600073689 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01AtanP4 * (q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P01AtanP4 * (q11EdgeS002G018082P01AtanDown ^ 2)) = q11EdgeS002G018082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01AtanDown ^ 2) 4 q11EdgeS002G018082P01AtanP4 q11EdgeS002G018082P01AtanP5 q11EdgeS002G018082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0cd879df5855b0ed : q11EdgeS002G018082P01AtanP6 = N3.frac (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanP6_exact : (q11EdgeS002G018082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P01AtanP6 = N3.frac (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0cd879df5855b0ed
  have hBridge2 : q11EdgeS002G018082P01AtanP5 = N3.frac (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eabedd3a27411ea9
  have hBridge3 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23489683867 : Int) * (23489683867 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (551765248171600073689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P01AtanDown ^ 2) = (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanDown) := pow_two q11EdgeS002G018082P01AtanDown
  have hBridge10 : (q11EdgeS002G018082P01AtanDown ^ 2) = N3.frac (551765248171600073689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51141294782042247638173540839802128803476137955140641763668486895682819460530878417438509201591231147449 : Int) * (551765248171600073689 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P01AtanP5 * (q11EdgeS002G018082P01AtanDown ^ 2)) = N3.frac (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P01AtanP5 * (q11EdgeS002G018082P01AtanDown ^ 2)) = q11EdgeS002G018082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P01AtanDown ^ 2) 5 q11EdgeS002G018082P01AtanP5 q11EdgeS002G018082P01AtanP6 q11EdgeS002G018082P01AtanP5_exact hBridge19
def q11EdgeS002G018082P01AtanSeries : QI := ⟨((15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Rat) / (3465 * 2 ^ 494)), ((15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS002G018082P01AtanShifted : QI := ⟨((15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Rat) / (3465 * 2 ^ 494)), ((15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS002G018082P01AtanPositive : QI := ⟨((5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101 : Rat) / (66089630126953125 * 2 ^ 494)), ((5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS002G018082P01AtanValue : QI := ⟨((1633377806653 : Rat) / 1099511627776), ((1633377806655 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be339b101cc7c758 : q11EdgeS002G018082P01AtanSeries.lo = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6dea8d6f08909ad : q11EdgeS002G018082P01AtanSeries.hi = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanSeries_exact : atser q11EdgeS002G018082P01AtanRatio = q11EdgeS002G018082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P01AtanRatio q11EdgeS002G018082P01AtanDown q11EdgeS002G018082P01AtanUp q11EdgeS002G018082P01AtanH0 q11EdgeS002G018082P01AtanP6 q11EdgeS002G018082P01AtanSeries
    q11EdgeS002G018082P01AtanDown_exact q11EdgeS002G018082P01AtanUp_exact q11EdgeS002G018082P01AtanH0_exact q11EdgeS002G018082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01AtanDown = N3.frac (23489683867) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G018082P01AtanUp = N3.frac (93958735469) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P01AtanH0 = N3.frac (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7c774684955b3818
  have hBridge7 : q11EdgeS002G018082P01AtanP6 = N3.frac (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0cd879df5855b0ed
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23489683867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23489683867 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23489683867 : Int) * (8512316617747785369747187426361778590677685345564377442006380901681963903029280550563547024063648840865424692791082333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (199951626326706159874729138357635521066867622058605876809396013577295740657863243777189428289443752958429816724358117878938821711 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanH0) = N3.frac (199951626326706159874729138357635521066867622058605876809396013577295740657863243777189428289443752958429816724358117878938821711) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23489683867 : Int) * (28217989207230496667703558917133315687658050767755963750064963964785444283245349017054188517858615530316881873310480424369361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (662831645840262317325753547834270435396599326132024225492937804245557006696575653208682079892720162609440109537245929906328292730798987 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) = N3.frac (662831645840262317325753547834270435396599326132024225492937804245557006696575653208682079892720162609440109537245929906328292730798987) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (662831645840262317325753547834270435396599326132024225492937804245557006696575653208682079892720162609440109537245929906328292730798987 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (50987049680020178255827195987251571953584563548617248114841369557350538976659665631437083068670781739187700733634302300486791748522999 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) / (13 : Rat)) = N3.frac (50987049680020178255827195987251571953584563548617248114841369557350538976659665631437083068670781739187700733634302300486791748522999) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((199951626326706159874729138357635521066867622058605876809396013577295740657863243777189428289443752958429816724358117878938821711 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (50987049680020178255827195987251571953584563548617248114841369557350538976659665631437083068670781739187700733634302300486791748522999 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanH0) - ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) / (13 : Rat))) = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((199951626326706159874729138357635521066867622058605876809396013577295740657863243777189428289443752958429816724358117878938821711 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (50987049680020178255827195987251571953584563548617248114841369557350538976659665631437083068670781739187700733634302300486791748522999 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (15107917733768383480704826385516006450448886744010109336647296092454109425700330362839834262960123585016395922355010109478692531303269595798577261853231 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanH0) + ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) / (13 : Rat))) = N3.frac (15107917733768383480704826385516006450448886744010109336647296092454109425700330362839834262960123585016395922355010109478692531303269595798577261853231) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((93958735469 : Int) * 274877906944 - (23489683867 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G018082P01AtanUp - q11EdgeS002G018082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((15107917733768383480704826385516006450448886744010109336647296092454109425700330362839834262960123585016395922355010109478692531303269595798577261853231 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanH0) + ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P01AtanUp - q11EdgeS002G018082P01AtanDown)) = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P01AtanSeries.lo = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be339b101cc7c758
  have hBridge52 : q11EdgeS002G018082P01AtanSeries.hi = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6dea8d6f08909ad
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanH0) - ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) / (13 : Rat))) = q11EdgeS002G018082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanH0) + ((q11EdgeS002G018082P01AtanDown * q11EdgeS002G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P01AtanUp - q11EdgeS002G018082P01AtanDown)) = q11EdgeS002G018082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fa31a46e308451e4 : q11EdgeS002G018082P01AtanShifted.lo = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72243bdd4341d6d2 : q11EdgeS002G018082P01AtanShifted.hi = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanShifted_exact : atanS q11EdgeS002G018082P01AtanReduced = q11EdgeS002G018082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P01AtanReduced q11EdgeS002G018082P01AtanRatio q11EdgeS002G018082P01AtanIndex q11EdgeS002G018082P01AtanSeries q11EdgeS002G018082P01AtanShifted
    q11EdgeS002G018082P01AtanIndex_exact q11EdgeS002G018082P01AtanRatio_exact q11EdgeS002G018082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01AtanSeries.lo = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be339b101cc7c758
  have hBridge5 : q11EdgeS002G018082P01AtanSeries.hi = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6dea8d6f08909ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P01AtanSeries.lo) = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P01AtanSeries.hi) = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P01AtanShifted.lo = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa31a46e308451e4
  have hBridge17 : q11EdgeS002G018082P01AtanShifted.hi = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_72243bdd4341d6d2
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P01AtanSeries.lo) = q11EdgeS002G018082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P01AtanSeries.hi) = q11EdgeS002G018082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ab38024440244bf4 : q11EdgeS002G018082P01AtanPositive.lo = N3.frac (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ef3f018742cf34e : q11EdgeS002G018082P01AtanPositive.hi = N3.frac (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P01AtanPositive_exact : atanP q11EdgeS002G018082P01AtanMagnitude = q11EdgeS002G018082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P01AtanMagnitude q11EdgeS002G018082P01AtanReduced q11EdgeS002G018082P01AtanShifted q11EdgeS002G018082P01AtanPositive
    q11EdgeS002G018082P01AtanReduced_exact q11EdgeS002G018082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01AtanMagnitude = N3.frac (79234020850163742223) (6770941040625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt7 : (1 : Int) * 6770941040625000000 < (79234020850163742223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72463079809538742222 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P01AtanShifted.lo = N3.frac (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa31a46e308451e4
  have hBridge24 : q11EdgeS002G018082P01AtanShifted.hi = N3.frac (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_72243bdd4341d6d2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (15107917733929567236204620169564224498086130629548372844793315745502132692270628931371861386436939712422680130653764806270098118921810229055738847967791 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P01AtanShifted.hi) = N3.frac (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (15107917733768030140450543845680693567980695090616470995621904174924673575009297923604726011477297726030730033837557538712608445588327222331759997470161 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P01AtanShifted.lo) = N3.frac (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P01AtanPositive.lo = N3.frac (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab38024440244bf4
  have hBridge46 : q11EdgeS002G018082P01AtanPositive.hi = N3.frac (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ef3f018742cf34e
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P01AtanShifted.hi) = q11EdgeS002G018082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P01AtanShifted.lo) = q11EdgeS002G018082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P01AtanValue_exact : atanI q11EdgeS002G018082P01AtanArgument = q11EdgeS002G018082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P01AtanArgument q11EdgeS002G018082P01AtanMagnitude q11EdgeS002G018082P01AtanPositive q11EdgeS002G018082P01AtanValue
    q11EdgeS002G018082P01AtanMagnitude_exact q11EdgeS002G018082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01AtanArgument = N3.frac (79234020850163742223) (6770941040625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt7 : (0 : Int) * 6770941040625000000 ≤ (79234020850163742223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79234020850163742223 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P01AtanPositive.lo = N3.frac (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab38024440244bf4
  have hBridge10 : q11EdgeS002G018082P01AtanPositive.hi = N3.frac (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ef3f018742cf34e
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1633377806653 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1391400769260147390181923153069386434492269921011174575815306066540825217505480662240794620269987401322348326106500770120423458047904612892358673262414229099696357376 rfl
  have hInt13 : (5021552448776492003275968530947807884832681771781238669890848136096468273077512091287848371805671079207638098443347642634592847632774363194444156570547987163865777101 : Int) * 1099511627776 < ((1633377806653 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1988867582878887947860962597316026455951134005343239498474374828803522618435296798295724331953449998699151772748397338733553803117324733540858657937585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P01AtanPositive.lo) = N3.frac (1633377806653) 1099511627776 := root129_rdn_cert (1633377806653 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1633377806655 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1398810870052860550889423554018315704983326995278402709463277819549681998571703006059842888352457072943203413757232650819521408538035090824556785608171266622128914431 rfl
  have hInt17 : (5021552448779573078880220266459333348123112790249731855428640480179256943433345623933956695743363743411412270673646029043374391273820914261250870926942333053746707507 : Int) * 1099511627776 ≤ (1633377806655 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1981457482086174787153462196367097185460076931076011364826403075794665837369074454476676063870980327078296685097665458034455852627194255608660545591828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS002G018082P01AtanPositive.hi) = N3.frac (1633377806655) 1099511627776 := root129_rup_cert (1633377806655 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P01AtanValue.lo = N3.frac (1633377806653) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082P01AtanValue.hi = N3.frac (1633377806655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633377806653 : Int) * 1099511627776 = (1633377806653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P01AtanPositive.lo) = q11EdgeS002G018082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633377806655 : Int) * 1099511627776 = (1633377806655 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P01AtanPositive.hi) = q11EdgeS002G018082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P01 : EV := ⟨⟨((-372290032193 : Rat) / 1099511627776), ((-372290032189 : Rat) / 1099511627776)⟩, ⟨((387670110161 : Rat) / 549755813888), ((775340220323 : Rat) / 1099511627776)⟩, ⟨((1633377806653 : Rat) / 1099511627776), ((1633377806655 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082P01AtU_exact : edge q11EdgeS002G018082P01U q11EdgeS002G018082Y = q11EdgeS002G018082P01 := by
  refine q11Edge082_exact q11EdgeS002G018082P01U q11EdgeS002G018082Y q11EdgeS002G018082P01LogArgument q11EdgeS002G018082P01AtanArgument q11EdgeS002G018082P01LogValue q11EdgeS002G018082P01AtanValue q11EdgeS002G018082P01
    q11EdgeS002G018082P01LogArgument_exact q11EdgeS002G018082P01AtanArgument_exact q11EdgeS002G018082P01LogValue_exact q11EdgeS002G018082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P01U = N3.frac (79234020850163742223) (39286303598317322500) := rfl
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
  have hInt17 : 0 < (39286303598317322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39286303598317322499 rfl
  have hInt18 : (0 : Int) * 39286303598317322500 ≤ (79234020850163742223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79234020850163742223 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P01LogValue.lo = N3.frac (387670110161) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G018082P01LogValue.hi = N3.frac (775340220323) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (387670110161 : Int) * (549755813888 : Int) = (387670110161 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) = N3.frac (387670110161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (775340220323 : Int) * (1099511627776 : Int) = (775340220323 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) = N3.frac (775340220323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P01AtanValue.lo = N3.frac (1633377806653) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082P01AtanValue.hi = N3.frac (1633377806655) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((387670110161 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162085703727 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) - (1 : Rat)) = N3.frac (-162085703727) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79234020850163742223 : Int) * (-162085703727 : Int) * (21597873809344002658276474880000 : Int) = (-12842702028618580981394778365121 : Int) * 39286303598317322500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) - (1 : Rat))) = N3.frac (-12842702028618580981394778365121) (21597873809344002658276474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1633377806653 : Int) * (1079893690467200132913823744 : Int) = (276487620647821096706953125 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.lo) = N3.frac (276487620647821096706953125) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12842702028618580981394778365121 : Int) * 1079893690467200132913823744 + (276487620647821096706953125 : Int) * 21597873809344002658276474880000) * (21597873809344002658276474880000 : Int) = (-7312949615662159047255715865121 : Int) * 21597873809344002658276474880000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.lo)) = N3.frac (-7312949615662159047255715865121) (21597873809344002658276474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((775340220323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324171407453 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) - (1 : Rat)) = N3.frac (-324171407453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79234020850163742223 : Int) * (-324171407453 : Int) * (43195747618688005316552949760000 : Int) = (-25685404057157927941939392988019 : Int) * 39286303598317322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25685404057157927941939392988019) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1633377806655 : Int) * (1079893690467200132913823744 : Int) = (276487620648159643758984375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.hi) = N3.frac (276487620648159643758984375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25685404057157927941939392988019 : Int) * 1079893690467200132913823744 + (276487620648159643758984375 : Int) * 43195747618688005316552949760000) * (43195747618688005316552949760000 : Int) = (-14625899231231542191580017988019 : Int) * 43195747618688005316552949760000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.hi)) = N3.frac (-14625899231231542191580017988019) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21597873809344002658276474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-372290032193 : Int) * 21597873809344002658276474880000 ≤ (-7312949615662159047255715865121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20456215726488954390417038639104 rfl
  have hInt80 : (-7312949615662159047255715865121 : Int) * 1099511627776 < ((-372290032193 : Int)+1) * 21597873809344002658276474880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141658082855048267859436240895 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.lo))) = N3.frac (-372290032193) 1099511627776 := root129_rdn_cert (-372290032193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43195747618688005316552949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-372290032189 : Int)-1) * 43195747618688005316552949760000 < (-14625899231231542191580017988019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13333372647420786627721618784255 rfl
  have hInt84 : (-14625899231231542191580017988019 : Int) * 1099511627776 ≤ (-372290032189 : Int) * 43195747618688005316552949760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29862374971267218688831330975744 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.hi))) = N3.frac (-372290032189) 1099511627776 := root129_rup_cert (-372290032189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P01.g.lo = N3.frac (-372290032193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-372290032193 : Int) * 1099511627776 = (-372290032193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.lo))) = q11EdgeS002G018082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P01.g.hi = N3.frac (-372290032189) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-372290032189 : Int) * 1099511627776 = (-372290032189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P01AtanValue.hi))) = q11EdgeS002G018082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P01.l.lo = N3.frac (387670110161) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (387670110161 : Int) * 549755813888 = (387670110161 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.lo) = q11EdgeS002G018082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P01.l.hi = N3.frac (775340220323) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (775340220323 : Int) * 1099511627776 = (775340220323 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P01LogValue.hi) = q11EdgeS002G018082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P01.a.lo = N3.frac (1633377806653) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633377806653 : Int) * 1099511627776 = (1633377806653 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082P01AtanValue.lo = q11EdgeS002G018082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P01.a.hi = N3.frac (1633377806655) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633377806655 : Int) * 1099511627776 = (1633377806655 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082P01AtanValue.hi = q11EdgeS002G018082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P01_exact : edge (q11EdgeS002G018082X - pinnedEdge 1) q11EdgeS002G018082Y = q11EdgeS002G018082P01 := by
  rw [q11EdgeS002G018082P01U_exact]
  exact q11EdgeS002G018082P01AtU_exact

end Li2Lean.P0.Q11Data
end
