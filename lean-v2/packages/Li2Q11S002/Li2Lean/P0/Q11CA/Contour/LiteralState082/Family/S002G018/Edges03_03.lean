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
def q11EdgeS002G018082P03U : Rat := ((34706222475292205799 : Rat) / 19643151799158661250)
def q11EdgeS002G018082P03LogArgument : Rat := ((1215983289148382834037341305528969228401 : Rat) / 385853412604790150437763350892251562500)
def q11EdgeS002G018082P03AtanArgument : Rat := ((11568740825097401933 : Rat) / 1128490173437500000)
theorem q11EdgeS002G018082P03U_exact : q11EdgeS002G018082X - pinnedEdge 3 = q11EdgeS002G018082P03U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (20 : Int) * 78572607196634645000) * (19643151799158661250 : Int) = (34706222475292205799 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 3) = N3.frac (34706222475292205799) (19643151799158661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P03U = N3.frac (34706222475292205799) (19643151799158661250) := rfl
  have hInt9 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34706222475292205799 : Int) * 19643151799158661250 = (34706222475292205799 : Int) * 19643151799158661250 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 3) = q11EdgeS002G018082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P03LogArgument_exact : q11EdgeS002G018082P03U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P03LogArgument := by
  have hBridge1 : q11EdgeS002G018082P03U = N3.frac (34706222475292205799) (19643151799158661250) := rfl
  have hInt2 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34706222475292205799 : Int) * (34706222475292205799 : Int) * (385853412604790150437763350892251562500 : Int) = (1204521878504477844562243649278969228401 : Int) * 19643151799158661250 * 19643151799158661250 := rfl
  have hBridge6 : (q11EdgeS002G018082P03U * q11EdgeS002G018082P03U) = N3.frac (1204521878504477844562243649278969228401) (385853412604790150437763350892251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03U ^ 2) = (q11EdgeS002G018082P03U * q11EdgeS002G018082P03U) := pow_two q11EdgeS002G018082P03U
  have hBridge8 : (q11EdgeS002G018082P03U ^ 2) = N3.frac (1204521878504477844562243649278969228401) (385853412604790150437763350892251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1204521878504477844562243649278969228401 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 385853412604790150437763350892251562500) * (385853412604790150437763350892251562500 : Int) = (1215983289148382834037341305528969228401 : Int) * 385853412604790150437763350892251562500 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P03U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (1215983289148382834037341305528969228401) (385853412604790150437763350892251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P03LogArgument = N3.frac (1215983289148382834037341305528969228401) (385853412604790150437763350892251562500) := rfl
  have hInt23 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1215983289148382834037341305528969228401 : Int) * 385853412604790150437763350892251562500 = (1215983289148382834037341305528969228401 : Int) * 385853412604790150437763350892251562500 := rfl
  have hBridge26 : ((q11EdgeS002G018082P03U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P03AtanArgument_exact : q11EdgeS002G018082P03U / q11EdgeS002G018082Y = q11EdgeS002G018082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P03U = N3.frac (34706222475292205799) (19643151799158661250) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128490173437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34706222475292205799 : Int) * 15714521439326929 * (1128490173437500000 : Int) = (11568740825097401933 : Int) * 19643151799158661250 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P03U / q11EdgeS002G018082Y) = N3.frac (11568740825097401933) (1128490173437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P03AtanArgument = N3.frac (11568740825097401933) (1128490173437500000) := rfl
  have hInt10 : (1128490173437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1128490173437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11568740825097401933 : Int) * 1128490173437500000 = (11568740825097401933 : Int) * 1128490173437500000 := rfl
  have hBridge13 : (q11EdgeS002G018082P03U / q11EdgeS002G018082Y) = q11EdgeS002G018082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P03LogK : Int := 2
def q11EdgeS002G018082P03LogDown : Rat := ((13535213863 : Rat) / 17179869184)
def q11EdgeS002G018082P03LogUp : Rat := ((866253687233 : Rat) / 1099511627776)
def q11EdgeS002G018082P03LogY : Rat := ((-3644655321 : Rat) / 30715083047)
theorem q11EdgeS002G018082P03LogK_exact : logRed q11EdgeS002G018082P03LogArgument = q11EdgeS002G018082P03LogK := by
  have hBridge1 : q11EdgeS002G018082P03LogArgument = N3.frac (1215983289148382834037341305528969228401) (385853412604790150437763350892251562500) := rfl
  have hInt2 : (385853412604790150437763350892251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (74022289198342840980782690976555831601 : Int) * 1215983289148382834037341305528969228401 + (-233274771582456432910613217586777443752 : Int) * 385853412604790150437763350892251562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P03LogArgument.num = (1215983289148382834037341305528969228401 : Int) ∧ q11EdgeS002G018082P03LogArgument.den = (385853412604790150437763350892251562500 : Nat) := N3.canonical hInt2 (74022289198342840980782690976555831601) (-233274771582456432910613217586777443752) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1215983289148382834037341305528969228401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1215983289148382834037341305528969228401 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1215983289148382834037341305528969228401 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 385853412604790150437763350892251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (385853412604790150437763350892251562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 385853412604790150437763350892251562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (771706825209580300875526701784503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1215983289148382834037341305528969228401 : Int) * 1 * (771706825209580300875526701784503125000 : Int) = (1215983289148382834037341305528969228401 : Int) * 385853412604790150437763350892251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P03LogArgument / pow2z (1 : Int)) = N3.frac (1215983289148382834037341305528969228401) (771706825209580300875526701784503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (771706825209580300875526701784503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771706825209580300875526701784503124999 rfl
  have hInt41 : (4 : Int) * 771706825209580300875526701784503125000 < (1215983289148382834037341305528969228401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561122566606827298609917109448895185202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1215983289148382834037341305528969228401 : Int) - (Nat.log2 385853412604790150437763350892251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G018082P03LogDown_exact : rdn (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK) = q11EdgeS002G018082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogArgument = N3.frac (1215983289148382834037341305528969228401) (385853412604790150437763350892251562500) := rfl
  have hInt10 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215983289148382834037341305528969228401 : Int) * 1 * (1543413650419160601751053403569006250000 : Int) = (1215983289148382834037341305528969228401 : Int) * 385853412604790150437763350892251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK) = N3.frac (1215983289148382834037341305528969228401) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1543413650419160601751053403569006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866253687232 : Int) * 1543413650419160601751053403569006250000 ≤ (1215983289148382834037341305528969228401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153953041179270227642892426045039666176 rfl
  have hInt18 : (1215983289148382834037341305528969228401 : Int) * 1099511627776 < ((866253687232 : Int)+1) * 1543413650419160601751053403569006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1389460609239890374108160977523966583823 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK)) = N3.frac (866253687232) 1099511627776 := root129_rdn_cert (866253687232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P03LogDown = N3.frac (13535213863) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866253687232 : Int) * 17179869184 = (13535213863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK)) = q11EdgeS002G018082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P03LogUp_exact : rup (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK) = q11EdgeS002G018082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogArgument = N3.frac (1215983289148382834037341305528969228401) (385853412604790150437763350892251562500) := rfl
  have hInt10 : (385853412604790150437763350892251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215983289148382834037341305528969228401 : Int) * 1 * (1543413650419160601751053403569006250000 : Int) = (1215983289148382834037341305528969228401 : Int) * 385853412604790150437763350892251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK) = N3.frac (1215983289148382834037341305528969228401) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1543413650419160601751053403569006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866253687233 : Int)-1) * 1543413650419160601751053403569006250000 < (1215983289148382834037341305528969228401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153953041179270227642892426045039666175 rfl
  have hInt18 : (1215983289148382834037341305528969228401 : Int) * 1099511627776 ≤ (866253687233 : Int) * 1543413650419160601751053403569006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1389460609239890374108160977523966583824 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK)) = N3.frac (866253687233) 1099511627776 := root129_rup_cert (866253687233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P03LogUp = N3.frac (866253687233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866253687233 : Int) * 1099511627776 = (866253687233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P03LogArgument / pow2z q11EdgeS002G018082P03LogK)) = q11EdgeS002G018082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P03LogY_exact : logCoordinate q11EdgeS002G018082P03LogDown = q11EdgeS002G018082P03LogY := by
  have hBridge1 : q11EdgeS002G018082P03LogDown = N3.frac (13535213863) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((13535213863 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3644655321 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P03LogDown - (1 : Rat)) = N3.frac (-3644655321) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((13535213863 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (30715083047 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P03LogDown + (1 : Rat)) = N3.frac (30715083047) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3644655321 : Int) * 17179869184 * (30715083047 : Int) = (-3644655321 : Int) * 17179869184 * (30715083047 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P03LogDown - (1 : Rat)) / (q11EdgeS002G018082P03LogDown + (1 : Rat))) = N3.frac (-3644655321) (30715083047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P03LogDown = ((q11EdgeS002G018082P03LogDown - (1 : Rat)) / (q11EdgeS002G018082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P03LogDown = N3.frac (-3644655321) (30715083047) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt23 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3644655321 : Int) * 30715083047 = (-3644655321 : Int) * 30715083047 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P03LogDown = q11EdgeS002G018082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P03LogH0 : Rat := ((289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508 : Rat) / 287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865)
def q11EdgeS002G018082P03LogH1 : Rat := ((307584780155198132181632372959922634760700624583531933031610811571339508904228874755169 : Rat) / 914946152913260839507935552886661464230178690012432474207148359785431849059452918293955)
def q11EdgeS002G018082P03LogH2 : Rat := ((65312273440785621794734597016473269503686945570127676449897165408 : Rat) / 323274086293753997505037927036326863895646173307219511741715011665)
def q11EdgeS002G018082P03LogH3 : Rat := ((9898830396614685408011720864187539611357015 : Rat) / 68532646125439655141913160306326331628907437)
def q11EdgeS002G018082P03LogH4 : Rat := ((10497131204105217363668 : Rat) / 93398216331826573616691)
def q11EdgeS002G018082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P03LogP1 : Rat := ((13283512408893613041 : Rat) / 943416326584106804209)
def q11EdgeS002G018082P03LogP2 : Rat := ((176451701917230598300946769723045267681 : Rat) / 890034365265450066778092990991251060115681)
def q11EdgeS002G018082P03LogP3 : Rat := ((2343898371987929583467772099009549012857582095281077427921 : Rat) / 839672951412348045467630979315134711417262787810959770757701329)
def q11EdgeS002G018082P03LogP4 : Rat := ((31135203109487200400211505315686047973668719480963042297468604493888943117761 : Rat) / 792161171353472588318558920248191743922232632045396081564630614532841427757102093761)
def q11EdgeS002G018082P03LogP5 : Rat := ((413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201 : Rat) / 747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049)
def q11EdgeS002G018082P03LogP6 : Rat := ((5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241 : Rat) / 705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241)
theorem q11EdgeS002G018082P03LogH6_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 6 0 = q11EdgeS002G018082P03LogH6 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P03LogH5_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 5 1 = q11EdgeS002G018082P03LogH5 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13283512408893613041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 943416326584106804209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH6)) = q11EdgeS002G018082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 5 0 q11EdgeS002G018082P03LogH6 q11EdgeS002G018082P03LogH5 q11EdgeS002G018082P03LogH6_exact hBridge32
theorem q11EdgeS002G018082P03LogH4_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 4 2 = q11EdgeS002G018082P03LogH4 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH4 = N3.frac (10497131204105217363668) (93398216331826573616691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10377579592425174846299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13283512408893613041 : Int) * (1 : Int) * (10377579592425174846299 : Int) = (13283512408893613041 : Int) * 943416326584106804209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH5) = N3.frac (13283512408893613041) (10377579592425174846299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10377579592425174846299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93398216331826573616691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10377579592425174846299 + (13283512408893613041 : Int) * 9) * (93398216331826573616691 : Int) = (10497131204105217363668 : Int) * 9 * 10377579592425174846299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH5)) = N3.frac (10497131204105217363668) (93398216331826573616691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93398216331826573616691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93398216331826573616691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10497131204105217363668 : Int) * 93398216331826573616691 = (10497131204105217363668 : Int) * 93398216331826573616691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH5)) = q11EdgeS002G018082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 4 1 q11EdgeS002G018082P03LogH5 q11EdgeS002G018082P03LogH4 q11EdgeS002G018082P03LogH5_exact hBridge32
theorem q11EdgeS002G018082P03LogH3_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 3 3 = q11EdgeS002G018082P03LogH3 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH3 = N3.frac (9898830396614685408011720864187539611357015) (68532646125439655141913160306326331628907437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P03LogH4 = N3.frac (10497131204105217363668) (93398216331826573616691) := rfl
  have hInt19 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93398216331826573616691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9790378017919950734559022900903761661272491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13283512408893613041 : Int) * (10497131204105217363668 : Int) * (9790378017919950734559022900903761661272491 : Int) = (15493196956390667636099709040539707154932 : Int) * 943416326584106804209 * 93398216331826573616691 := rfl
  have hBridge23 : ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH4) = N3.frac (15493196956390667636099709040539707154932) (9790378017919950734559022900903761661272491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9790378017919950734559022900903761661272491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68532646125439655141913160306326331628907437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9790378017919950734559022900903761661272491 + (15493196956390667636099709040539707154932 : Int) * 7) * (68532646125439655141913160306326331628907437 : Int) = (9898830396614685408011720864187539611357015 : Int) * 7 * 9790378017919950734559022900903761661272491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH4)) = N3.frac (9898830396614685408011720864187539611357015) (68532646125439655141913160306326331628907437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68532646125439655141913160306326331628907437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68532646125439655141913160306326331628907437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9898830396614685408011720864187539611357015 : Int) * 68532646125439655141913160306326331628907437 = (9898830396614685408011720864187539611357015 : Int) * 68532646125439655141913160306326331628907437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH4)) = q11EdgeS002G018082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 3 2 q11EdgeS002G018082P03LogH4 q11EdgeS002G018082P03LogH3 q11EdgeS002G018082P03LogH4_exact hBridge32
theorem q11EdgeS002G018082P03LogH2_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 2 4 = q11EdgeS002G018082P03LogH2 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH2 = N3.frac (65312273440785621794734597016473269503686945570127676449897165408) (323274086293753997505037927036326863895646173307219511741715011665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P03LogH3 = N3.frac (9898830396614685408011720864187539611357015) (68532646125439655141913160306326331628907437) := rfl
  have hInt19 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68532646125439655141913160306326331628907437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64654817258750799501007585407265372779129234661443902348343002333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13283512408893613041 : Int) * (9898830396614685408011720864187539611357015 : Int) * (64654817258750799501007585407265372779129234661443902348343002333 : Int) = (131491236406964458745402321841579344911542181736754820310832615 : Int) * 943416326584106804209 * 68532646125439655141913160306326331628907437 := rfl
  have hBridge23 : ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH3) = N3.frac (131491236406964458745402321841579344911542181736754820310832615) (64654817258750799501007585407265372779129234661443902348343002333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64654817258750799501007585407265372779129234661443902348343002333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323274086293753997505037927036326863895646173307219511741715011665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64654817258750799501007585407265372779129234661443902348343002333 + (131491236406964458745402321841579344911542181736754820310832615 : Int) * 5) * (323274086293753997505037927036326863895646173307219511741715011665 : Int) = (65312273440785621794734597016473269503686945570127676449897165408 : Int) * 5 * 64654817258750799501007585407265372779129234661443902348343002333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH3)) = N3.frac (65312273440785621794734597016473269503686945570127676449897165408) (323274086293753997505037927036326863895646173307219511741715011665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323274086293753997505037927036326863895646173307219511741715011665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323274086293753997505037927036326863895646173307219511741715011665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65312273440785621794734597016473269503686945570127676449897165408 : Int) * 323274086293753997505037927036326863895646173307219511741715011665 = (65312273440785621794734597016473269503686945570127676449897165408 : Int) * 323274086293753997505037927036326863895646173307219511741715011665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH3)) = q11EdgeS002G018082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 2 3 q11EdgeS002G018082P03LogH3 q11EdgeS002G018082P03LogH2 q11EdgeS002G018082P03LogH3_exact hBridge32
theorem q11EdgeS002G018082P03LogH1_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 1 5 = q11EdgeS002G018082P03LogH1 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH1 = N3.frac (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169) (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P03LogH2 = N3.frac (65312273440785621794734597016473269503686945570127676449897165408) (323274086293753997505037927036326863895646173307219511741715011665) := rfl
  have hInt19 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323274086293753997505037927036326863895646173307219511741715011665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304982050971086946502645184295553821410059563337477491402382786595143949686484306097985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13283512408893613041 : Int) * (65312273440785621794734597016473269503686945570127676449897165408 : Int) * (304982050971086946502645184295553821410059563337477491402382786595143949686484306097985 : Int) = (867576394703728559662396221456271116880353748684813876409341658731853072581522885728 : Int) * 943416326584106804209 * 323274086293753997505037927036326863895646173307219511741715011665 := rfl
  have hBridge23 : ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH2) = N3.frac (867576394703728559662396221456271116880353748684813876409341658731853072581522885728) (304982050971086946502645184295553821410059563337477491402382786595143949686484306097985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304982050971086946502645184295553821410059563337477491402382786595143949686484306097985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304982050971086946502645184295553821410059563337477491402382786595143949686484306097985 + (867576394703728559662396221456271116880353748684813876409341658731853072581522885728 : Int) * 3) * (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 : Int) = (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169 : Int) * 3 * 304982050971086946502645184295553821410059563337477491402382786595143949686484306097985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH2)) = N3.frac (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169) (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169 : Int) * 914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 = (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169 : Int) * 914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH2)) = q11EdgeS002G018082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 1 4 q11EdgeS002G018082P03LogH2 q11EdgeS002G018082P03LogH1 q11EdgeS002G018082P03LogH2_exact hBridge32
theorem q11EdgeS002G018082P03LogH0_exact : hsum (q11EdgeS002G018082P03LogY ^ 2) 0 6 = q11EdgeS002G018082P03LogH0 := by
  have hBridge1 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt2 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge6 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge8 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P03LogH0 = N3.frac (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508) (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P03LogH1 = N3.frac (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169) (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955) := rfl
  have hInt19 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13283512408893613041 : Int) * (307584780155198132181632372959922634760700624583531933031610811571339508904228874755169 : Int) * (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) = (1361935414659462775097646930254654824902860498067312752438105533643941476722231142825839972055642233519643 : Int) * 943416326584106804209 * 914946152913260839507935552886661464230178690012432474207148359785431849059452918293955 := rfl
  have hBridge23 : ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH1) = N3.frac (1361935414659462775097646930254654824902860498067312752438105533643941476722231142825839972055642233519643) (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 + (1361935414659462775097646930254654824902860498067312752438105533643941476722231142825839972055642233519643 : Int) * 1) * (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) = (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508 : Int) * 1 * 287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH1)) = N3.frac (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508) (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508 : Int) * 287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 = (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508 : Int) * 287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P03LogY ^ 2) * q11EdgeS002G018082P03LogH1)) = q11EdgeS002G018082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 0 5 q11EdgeS002G018082P03LogH1 q11EdgeS002G018082P03LogH0 q11EdgeS002G018082P03LogH1_exact hBridge32
theorem q11EdgeS002G018082P03LogP0_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P03LogP0 := by
  have hBridge1 : q11EdgeS002G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P03LogP1_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P03LogP1 := by
  have hBridge1 : q11EdgeS002G018082P03LogP1 = N3.frac (13283512408893613041) (943416326584106804209) := rfl
  have hBridge2 : q11EdgeS002G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt4 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge8 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge10 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13283512408893613041 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 1 * 943416326584106804209 := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogP0 * (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13283512408893613041 : Int) * 943416326584106804209 = (13283512408893613041 : Int) * 943416326584106804209 := rfl
  have hBridge19 : (q11EdgeS002G018082P03LogP0 * (q11EdgeS002G018082P03LogY ^ 2)) = q11EdgeS002G018082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 0 q11EdgeS002G018082P03LogP0 q11EdgeS002G018082P03LogP1 q11EdgeS002G018082P03LogP0_exact hBridge19
theorem q11EdgeS002G018082P03LogP2_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P03LogP2 := by
  have hBridge1 : q11EdgeS002G018082P03LogP2 = N3.frac (176451701917230598300946769723045267681) (890034365265450066778092990991251060115681) := rfl
  have hBridge2 : q11EdgeS002G018082P03LogP1 = N3.frac (13283512408893613041) (943416326584106804209) := rfl
  have hBridge3 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt4 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge8 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge10 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge9.trans hBridge8
  have hInt11 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890034365265450066778092990991251060115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13283512408893613041 : Int) * (13283512408893613041 : Int) * (890034365265450066778092990991251060115681 : Int) = (176451701917230598300946769723045267681 : Int) * 943416326584106804209 * 943416326584106804209 := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogP1 * (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (176451701917230598300946769723045267681) (890034365265450066778092990991251060115681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890034365265450066778092990991251060115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890034365265450066778092990991251060115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176451701917230598300946769723045267681 : Int) * 890034365265450066778092990991251060115681 = (176451701917230598300946769723045267681 : Int) * 890034365265450066778092990991251060115681 := rfl
  have hBridge19 : (q11EdgeS002G018082P03LogP1 * (q11EdgeS002G018082P03LogY ^ 2)) = q11EdgeS002G018082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 1 q11EdgeS002G018082P03LogP1 q11EdgeS002G018082P03LogP2 q11EdgeS002G018082P03LogP1_exact hBridge19
theorem q11EdgeS002G018082P03LogP3_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P03LogP3 := by
  have hBridge1 : q11EdgeS002G018082P03LogP3 = N3.frac (2343898371987929583467772099009549012857582095281077427921) (839672951412348045467630979315134711417262787810959770757701329) := rfl
  have hBridge2 : q11EdgeS002G018082P03LogP2 = N3.frac (176451701917230598300946769723045267681) (890034365265450066778092990991251060115681) := rfl
  have hBridge3 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt4 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge8 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge10 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge9.trans hBridge8
  have hInt11 : (890034365265450066778092990991251060115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839672951412348045467630979315134711417262787810959770757701329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176451701917230598300946769723045267681 : Int) * (13283512408893613041 : Int) * (839672951412348045467630979315134711417262787810959770757701329 : Int) = (2343898371987929583467772099009549012857582095281077427921 : Int) * 890034365265450066778092990991251060115681 * 943416326584106804209 := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogP2 * (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (2343898371987929583467772099009549012857582095281077427921) (839672951412348045467630979315134711417262787810959770757701329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839672951412348045467630979315134711417262787810959770757701329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839672951412348045467630979315134711417262787810959770757701329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2343898371987929583467772099009549012857582095281077427921 : Int) * 839672951412348045467630979315134711417262787810959770757701329 = (2343898371987929583467772099009549012857582095281077427921 : Int) * 839672951412348045467630979315134711417262787810959770757701329 := rfl
  have hBridge19 : (q11EdgeS002G018082P03LogP2 * (q11EdgeS002G018082P03LogY ^ 2)) = q11EdgeS002G018082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 2 q11EdgeS002G018082P03LogP2 q11EdgeS002G018082P03LogP3 q11EdgeS002G018082P03LogP2_exact hBridge19
theorem q11EdgeS002G018082P03LogP4_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P03LogP4 := by
  have hBridge1 : q11EdgeS002G018082P03LogP4 = N3.frac (31135203109487200400211505315686047973668719480963042297468604493888943117761) (792161171353472588318558920248191743922232632045396081564630614532841427757102093761) := rfl
  have hBridge2 : q11EdgeS002G018082P03LogP3 = N3.frac (2343898371987929583467772099009549012857582095281077427921) (839672951412348045467630979315134711417262787810959770757701329) := rfl
  have hBridge3 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt4 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge8 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge10 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge9.trans hBridge8
  have hInt11 : (839672951412348045467630979315134711417262787810959770757701329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792161171353472588318558920248191743922232632045396081564630614532841427757102093761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343898371987929583467772099009549012857582095281077427921 : Int) * (13283512408893613041 : Int) * (792161171353472588318558920248191743922232632045396081564630614532841427757102093761 : Int) = (31135203109487200400211505315686047973668719480963042297468604493888943117761 : Int) * 839672951412348045467630979315134711417262787810959770757701329 * 943416326584106804209 := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogP3 * (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (31135203109487200400211505315686047973668719480963042297468604493888943117761) (792161171353472588318558920248191743922232632045396081564630614532841427757102093761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (792161171353472588318558920248191743922232632045396081564630614532841427757102093761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (792161171353472588318558920248191743922232632045396081564630614532841427757102093761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31135203109487200400211505315686047973668719480963042297468604493888943117761 : Int) * 792161171353472588318558920248191743922232632045396081564630614532841427757102093761 = (31135203109487200400211505315686047973668719480963042297468604493888943117761 : Int) * 792161171353472588318558920248191743922232632045396081564630614532841427757102093761 := rfl
  have hBridge19 : (q11EdgeS002G018082P03LogP3 * (q11EdgeS002G018082P03LogY ^ 2)) = q11EdgeS002G018082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 3 q11EdgeS002G018082P03LogP3 q11EdgeS002G018082P03LogP4 q11EdgeS002G018082P03LogP3_exact hBridge19
theorem q11EdgeS002G018082P03LogP5_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P03LogP5 := by
  have hBridge1 : q11EdgeS002G018082P03LogP5 = N3.frac (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201) (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049) := rfl
  have hBridge2 : q11EdgeS002G018082P03LogP4 = N3.frac (31135203109487200400211505315686047973668719480963042297468604493888943117761) (792161171353472588318558920248191743922232632045396081564630614532841427757102093761) := rfl
  have hBridge3 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt4 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge8 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge10 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge9.trans hBridge8
  have hInt11 : (792161171353472588318558920248191743922232632045396081564630614532841427757102093761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31135203109487200400211505315686047973668719480963042297468604493888943117761 : Int) * (13283512408893613041 : Int) * (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 : Int) = (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201 : Int) * 792161171353472588318558920248191743922232632045396081564630614532841427757102093761 * 943416326584106804209 := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogP4 * (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201) (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201 : Int) * 747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 = (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201 : Int) * 747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 := rfl
  have hBridge19 : (q11EdgeS002G018082P03LogP4 * (q11EdgeS002G018082P03LogY ^ 2)) = q11EdgeS002G018082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 4 q11EdgeS002G018082P03LogP4 q11EdgeS002G018082P03LogP5 q11EdgeS002G018082P03LogP4_exact hBridge19
theorem q11EdgeS002G018082P03LogP6_exact : (q11EdgeS002G018082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P03LogP6 := by
  have hBridge1 : q11EdgeS002G018082P03LogP6 = N3.frac (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241) (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241) := rfl
  have hBridge2 : q11EdgeS002G018082P03LogP5 = N3.frac (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201) (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049) := rfl
  have hBridge3 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hInt4 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge8 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge10 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge9.trans hBridge8
  have hInt11 : (747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413584856858296232566213609785482995599049566837865884489812360621070882342594813054226428321201 : Int) * (13283512408893613041 : Int) * (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 : Int) = (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241 : Int) * 747337782340856286830940286832313018945086520095051238212791054124022954857541435546271792775680387440049 * 943416326584106804209 := rfl
  have hBridge15 : (q11EdgeS002G018082P03LogP5 * (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241) (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241 : Int) * 705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 = (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241 : Int) * 705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 := rfl
  have hBridge19 : (q11EdgeS002G018082P03LogP5 * (q11EdgeS002G018082P03LogY ^ 2)) = q11EdgeS002G018082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03LogY ^ 2) 5 q11EdgeS002G018082P03LogP5 q11EdgeS002G018082P03LogP6 q11EdgeS002G018082P03LogP5_exact hBridge19
def q11EdgeS002G018082P03LogPositive : QI := ⟨((1262075282537 : Rat) / 1099511627776), ((78879705159 : Rat) / 68719476736)⟩
theorem q11EdgeS002G018082P03LogPositive_exact : logPos q11EdgeS002G018082P03LogArgument q11EdgeS002G018082P03LogK = q11EdgeS002G018082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P03LogArgument q11EdgeS002G018082P03LogK q11EdgeS002G018082P03LogDown q11EdgeS002G018082P03LogUp q11EdgeS002G018082P03LogY q11EdgeS002G018082P03LogH0 q11EdgeS002G018082P03LogP6 q11EdgeS002G018082P03LogPositive
    q11EdgeS002G018082P03LogDown_exact q11EdgeS002G018082P03LogUp_exact q11EdgeS002G018082P03LogY_exact q11EdgeS002G018082P03LogH0_exact q11EdgeS002G018082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03LogDown = N3.frac (13535213863) (17179869184) := rfl
  have hBridge5 : q11EdgeS002G018082P03LogUp = N3.frac (866253687233) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P03LogY = N3.frac (-3644655321) (30715083047) := rfl
  have hBridge7 : q11EdgeS002G018082P03LogH0 = N3.frac (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508) (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865) := rfl
  have hBridge8 : q11EdgeS002G018082P03LogP6 = N3.frac (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241) (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (13535213863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13535213862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (30715083047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30715083046 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3644655321 : Int) * 1 < (0 : Int) * 30715083047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3644655320 rfl
  have hBridge16 : q11EdgeS002G018082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082P03LogY) = N3.frac (3644655321) (30715083047) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3644655321) (30715083047))
  have hInt18 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3644655321 : Int) * (289086981615889133205009657360695167118761170734662039464362661371392779096875683828140480190692591397938508 : Int) * (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) = (-1053622405778179507481716231556044457098377139846275481270501363640967849516405535539745850662502847913775411613001068 : Int) * 30715083047 * 287725046201229670429912010430440512293858310236594726711924555837748837620153452685314640218636949164418865 := rfl
  have hBridge22 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0) = N3.frac (-1053622405778179507481716231556044457098377139846275481270501363640967849516405535539745850662502847913775411613001068) (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1053622405778179507481716231556044457098377139846275481270501363640967849516405535539745850662502847913775411613001068 : Int) * (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) = (-2107244811556359014963432463112088914196754279692550962541002727281935699032811071079491701325005695827550823226002136 : Int) * 1 * 8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) = N3.frac (-2107244811556359014963432463112088914196754279692550962541002727281935699032811071079491701325005695827550823226002136) (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21655689738061775230921648197029178804752306177774320420614431686694892515300620099037492597029061243172186443682643202694836773226216327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3644655321 : Int) * (5493859578207666724681643969626270968008977131448873100992035328890861608939350105968976492170409869476684950382241 : Int) * (21655689738061775230921648197029178804752306177774320420614431686694892515300620099037492597029061243172186443682643202694836773226216327 : Int) = (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * 30715083047 * 705050665333523401523806669362093709619274081911757769652187380155934647742012992612225138517596704291671337563179963968366241 := rfl
  have hBridge32 : ((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) = N3.frac (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361) (21655689738061775230921648197029178804752306177774320420614431686694892515300620099037492597029061243172186443682643202694836773226216327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (30715083047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3644655321 : Int) * (-3644655321 : Int) * (943416326584106804209 : Int) = (13283512408893613041 : Int) * 30715083047 * 30715083047 := rfl
  have hBridge37 : (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) = N3.frac (13283512408893613041) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082P03LogY ^ 2) = (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogY) := pow_two q11EdgeS002G018082P03LogY
  have hBridge39 : (q11EdgeS002G018082P03LogY ^ 2) = N3.frac (13283512408893613041) (943416326584106804209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 943416326584106804209 - (13283512408893613041 : Int) * 1) * (943416326584106804209 : Int) = (930132814175213191168 : Int) * 1 * 943416326584106804209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2)) = N3.frac (930132814175213191168) (943416326584106804209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21655689738061775230921648197029178804752306177774320420614431686694892515300620099037492597029061243172186443682643202694836773226216327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (943416326584106804209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21350772793916598750142341153342614549170688563370626141753415593840157817659445702865666776024380187926928949506735767120740906805755904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (930132814175213191168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * 943416326584106804209 * (21350772793916598750142341153342614549170688563370626141753415593840157817659445702865666776024380187926928949506735767120740906805755904 : Int) = (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * 21655689738061775230921648197029178804752306177774320420614431686694892515300620099037492597029061243172186443682643202694836773226216327 * (930132814175213191168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))) = N3.frac (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361) (21350772793916598750142341153342614549170688563370626141753415593840157817659445702865666776024380187926928949506735767120740906805755904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21350772793916598750142341153342614549170688563370626141753415593840157817659445702865666776024380187926928949506735767120740906805755904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * (10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 : Int) = (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * 1 * 21350772793916598750142341153342614549170688563370626141753415593840157817659445702865666776024380187926928949506735767120740906805755904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2)))) = N3.frac (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361) (10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G018082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G018082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((866253687233 : Int) * 17179869184 - (13535213863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS002G018082P03LogUp - q11EdgeS002G018082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866253687232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13535213863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (866253687232 : Int) = (1 : Int) * 1099511627776 * (13535213863 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082P03LogUp - q11EdgeS002G018082P03LogDown) / q11EdgeS002G018082P03LogDown) = N3.frac (1) (866253687232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2107244811556359014963432463112088914196754279692550962541002727281935699032811071079491701325005695827550823226002136 : Int) * 10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 - (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * 8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655) * (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) = (-980008773372225450543251440299988916288470066568975038821774708524839261397976298830269374431327117460066271588742282926004728784825596409 : Int) * 8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 * 10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) = N3.frac (-980008773372225450543251440299988916288470066568975038821774708524839261397976298830269374431327117460066271588742282926004728784825596409) (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-980008773372225450543251440299988916288470066568975038821774708524839261397976298830269374431327117460066271588742282926004728784825596409 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520) * (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 : Int) = (449914359388951879738997109872729096987588615706895630924184823704078577335062599173066731473438992029528740809275206636347877615279389192767306828595543 : Int) * 4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogK : Rat) * L2.lo)) = N3.frac (449914359388951879738997109872729096987588615706895630924184823704078577335062599173066731473438992029528740809275206636347877615279389192767306828595543) (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2107244811556359014963432463112088914196754279692550962541002727281935699032811071079491701325005695827550823226002136 : Int) * 10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 + (20023224544541388171105595724925950864941739277902451786984391940062063791295423530001744033112799169539115289851255644554361 : Int) * 8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655) * (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) = (-980008773356807567643954571408237607580277084402969899577789820648861279604128509710971898313225774554569416228197164152819261938518738439 : Int) * 8837498688772681200775187593273710551899082466968097249439031977755044205030731140113224331640360130727842695968481655 * 10675386396958299375071170576671307274585344281685313070876707796920078908829722851432833388012190093963464474753367883560370453402877952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) = N3.frac (-980008773356807567643954571408237607580277084402969899577789820648861279604128509710971898313225774554569416228197164152819261938518738439) (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866253687232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-980008773356807567643954571408237607580277084402969899577789820648861279604128509710971898313225774554569416228197164152819261938518738439 : Int) * 866253687232 + (1 : Int) * 4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520) * (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) = (-980008773352062971663114377891292177510105142353347815841785448403650255017833995416016734698006388024381065628804868020842124469143619079 : Int) * 4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 * 866253687232 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogUp - q11EdgeS002G018082P03LogDown) / q11EdgeS002G018082P03LogDown)) = N3.frac (-980008773352062971663114377891292177510105142353347815841785448403650255017833995416016734698006388024381065628804868020842124469143619079) (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-980008773352062971663114377891292177510105142353347815841785448403650255017833995416016734698006388024381065628804868020842124469143619079 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520) * (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 : Int) = (449914359390874723566088051295606850178312962397995191621875785085808342029726349670682650633625722989543893518159140779177245439952285635213203477872297 : Int) * 4110023762828945259402400672018453300715357548448845532287532501814230379899443297801640854384693186175933822780046635170742624560108011520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogUp - q11EdgeS002G018082P03LogDown) / q11EdgeS002G018082P03LogDown)) + ((q11EdgeS002G018082P03LogK : Rat) * L2.hi)) = N3.frac (449914359390874723566088051295606850178312962397995191621875785085808342029726349670682650633625722989543893518159140779177245439952285635213203477872297) (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262075282537 : Int) * 391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 ≤ (449914359388951879738997109872729096987588615706895630924184823704078577335062599173066731473438992029528740809275206636347877615279389192767306828595543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308603248858616832608540081682608900876766037530917241914980569223416063999593919392292557414744092148955403681099046400036416380780177104725707868602368 rfl
  have hInt115 : (449914359388951879738997109872729096987588615706895630924184823704078577335062599173066731473438992029528740809275206636347877615279389192767306828595543 : Int) * 1099511627776 < ((1262075282537 : Int)+1) * 391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83359161384316942282588522445127505517749719881883120890150627925310435548311363372298741106745355080042191417400884474858929741971822895274292131397631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogK : Rat) * L2.lo))) = N3.frac (1262075282537) 1099511627776 := root129_rdn_cert (1262075282537 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262075282544 : Int)-1) * 391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 < (449914359390874723566088051295606850178312962397995191621875785085808342029726349670682650633625722989543893518159140779177245439952285635213203477872297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71017933684808673914352433907094677354708927050818258512241072310252997326971505872084216248243133345160118727200956273800881826635500762873671526121471 rfl
  have hInt119 : (449914359390874723566088051295606850178312962397995191621875785085808342029726349670682650633625722989543893518159140779177245439952285635213203477872297 : Int) * 1099511627776 ≤ (1262075282544 : Int) * 391962410242933774891128604127736406394515757412800362805131197148726499547905282764591298521489447228997595098499930874895346122752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320944476558125100976776170220641729039806830361982104292890124838473502220933776892507082273246313883837476371298974601094464296116499237126328473878528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogUp - q11EdgeS002G018082P03LogDown) / q11EdgeS002G018082P03LogDown)) + ((q11EdgeS002G018082P03LogK : Rat) * L2.hi))) = N3.frac (1262075282544) 1099511627776 := root129_rup_cert (1262075282544 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082P03LogPositive.lo = N3.frac (1262075282537) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G018082P03LogPositive.hi = N3.frac (78879705159) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262075282537 : Int) * 1099511627776 = (1262075282537 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogK : Rat) * L2.lo))) = q11EdgeS002G018082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262075282544 : Int) * 68719476736 = (78879705159 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082P03LogY * q11EdgeS002G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P03LogY) * q11EdgeS002G018082P03LogP6) / ((1 : Rat) - (q11EdgeS002G018082P03LogY ^ 2))))) + ((q11EdgeS002G018082P03LogUp - q11EdgeS002G018082P03LogDown) / q11EdgeS002G018082P03LogDown)) + ((q11EdgeS002G018082P03LogK : Rat) * L2.hi))) = q11EdgeS002G018082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082P03LogValue : QI := ⟨((1262075282537 : Rat) / 1099511627776), ((78879705159 : Rat) / 68719476736)⟩
theorem q11EdgeS002G018082P03LogValue_exact : logI q11EdgeS002G018082P03LogArgument = q11EdgeS002G018082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P03LogArgument q11EdgeS002G018082P03LogK q11EdgeS002G018082P03LogPositive q11EdgeS002G018082P03LogValue q11EdgeS002G018082P03LogK_exact q11EdgeS002G018082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03LogArgument = N3.frac (1215983289148382834037341305528969228401) (385853412604790150437763350892251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (385853412604790150437763350892251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385853412604790150437763350892251562499 rfl
  have hInt7 : (0 : Int) * 385853412604790150437763350892251562500 < (1215983289148382834037341305528969228401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215983289148382834037341305528969228400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P03LogPositive.lo = N3.frac (1262075282537) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082P03LogPositive.hi = N3.frac (78879705159) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G018082P03LogValue.lo = N3.frac (1262075282537) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082P03LogValue.hi = N3.frac (78879705159) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1262075282537 : Int) * 1099511627776 = (1262075282537 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082P03LogPositive.lo = q11EdgeS002G018082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78879705159 : Int) * 68719476736 = (78879705159 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G018082P03LogPositive.hi = q11EdgeS002G018082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P03AtanMagnitude : Rat := ((11568740825097401933 : Rat) / 1128490173437500000)
def q11EdgeS002G018082P03AtanReduced : Rat := ((1128490173437500000 : Rat) / 11568740825097401933)
def q11EdgeS002G018082P03AtanRatio : Rat := ((1128490173437500000 : Rat) / 11568740825097401933)
def q11EdgeS002G018082P03AtanDown : Rat := ((53626755335 : Rat) / 549755813888)
def q11EdgeS002G018082P03AtanUp : Rat := ((107253510671 : Rat) / 1099511627776)
def q11EdgeS002G018082P03AtanIndex : Nat := 0
theorem q11EdgeS002G018082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P03AtanArgument = q11EdgeS002G018082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P03AtanArgument = N3.frac (11568740825097401933) (1128490173437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1128490173437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128490173437499999 rfl
  have hInt5 : (0 : Int) * 1128490173437500000 ≤ (11568740825097401933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11568740825097401933 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P03AtanMagnitude = N3.frac (11568740825097401933) (1128490173437500000) := rfl
  have hInt8 : (1128490173437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1128490173437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11568740825097401933 : Int) * 1128490173437500000 = (11568740825097401933 : Int) * 1128490173437500000 := rfl
  have hBridge11 : q11EdgeS002G018082P03AtanArgument = q11EdgeS002G018082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P03AtanMagnitude = q11EdgeS002G018082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P03AtanMagnitude = N3.frac (11568740825097401933) (1128490173437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1128490173437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128490173437499999 rfl
  have hInt5 : (1 : Int) * 1128490173437500000 < (11568740825097401933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10440250651659901932 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1128490173437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1128490173437500000 * (11568740825097401933 : Int) = (1128490173437500000 : Int) * 1 * (11568740825097401933 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P03AtanMagnitude) = N3.frac (1128490173437500000) (11568740825097401933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P03AtanReduced = N3.frac (1128490173437500000) (11568740825097401933) := rfl
  have hInt14 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128490173437500000 : Int) * 11568740825097401933 = (1128490173437500000 : Int) * 11568740825097401933 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P03AtanMagnitude) = q11EdgeS002G018082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P03AtanIndex_exact : atIdx q11EdgeS002G018082P03AtanReduced = q11EdgeS002G018082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P03AtanReduced = N3.frac (1128490173437500000) (11568740825097401933) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11568740825097401933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11568740825097401932 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1128490173437500000 : Int) * 8 < (1 : Int) * 11568740825097401933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2540819437597401932 rfl
  have hBridge13 : q11EdgeS002G018082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P03AtanIndex]
theorem q11EdgeS002G018082P03AtanRatio_exact : (q11EdgeS002G018082P03AtanReduced - (q11EdgeS002G018082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P03AtanReduced * ((q11EdgeS002G018082P03AtanIndex : Rat) / 4)) = q11EdgeS002G018082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P03AtanReduced = N3.frac (1128490173437500000) (11568740825097401933) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1128490173437500000 : Int) * 1 - (0 : Int) * 11568740825097401933) * (11568740825097401933 : Int) = (1128490173437500000 : Int) * 11568740825097401933 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P03AtanReduced - ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1128490173437500000) (11568740825097401933) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1128490173437500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11568740825097401933 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P03AtanReduced * ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P03AtanReduced * ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1128490173437500000 : Int) * 1 * (11568740825097401933 : Int) = (1128490173437500000 : Int) * 11568740825097401933 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P03AtanReduced - ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P03AtanReduced * ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1128490173437500000) (11568740825097401933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P03AtanRatio = N3.frac (1128490173437500000) (11568740825097401933) := rfl
  have hInt35 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11568740825097401933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1128490173437500000 : Int) * 11568740825097401933 = (1128490173437500000 : Int) * 11568740825097401933 := rfl
  have hBridge38 : ((q11EdgeS002G018082P03AtanReduced - ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P03AtanReduced * ((q11EdgeS002G018082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P03AtanDown_exact : rdn q11EdgeS002G018082P03AtanRatio = q11EdgeS002G018082P03AtanDown := by
  have hBridge1 : q11EdgeS002G018082P03AtanRatio = N3.frac (1128490173437500000) (11568740825097401933) := rfl
  have hInt2 : 0 < (11568740825097401933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107253510670 : Int) * 11568740825097401933 ≤ (1128490173437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2437380389705874890 rfl
  have hInt4 : (1128490173437500000 : Int) * 1099511627776 < ((107253510670 : Int)+1) * 11568740825097401933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9131360435391527042 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P03AtanRatio) = N3.frac (107253510670) 1099511627776 := root129_rdn_cert (107253510670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107253510670 : Int) * 549755813888 = (53626755335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P03AtanRatio) = q11EdgeS002G018082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P03AtanUp_exact : rup q11EdgeS002G018082P03AtanRatio = q11EdgeS002G018082P03AtanUp := by
  have hBridge1 : q11EdgeS002G018082P03AtanRatio = N3.frac (1128490173437500000) (11568740825097401933) := rfl
  have hInt2 : 0 < (11568740825097401933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107253510671 : Int)-1) * 11568740825097401933 < (1128490173437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2437380389705874889 rfl
  have hInt4 : (1128490173437500000 : Int) * 1099511627776 ≤ (107253510671 : Int) * 11568740825097401933 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9131360435391527043 rfl
  have hBridge5 : (rup q11EdgeS002G018082P03AtanRatio) = N3.frac (107253510671) 1099511627776 := root129_rup_cert (107253510671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P03AtanUp = N3.frac (107253510671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107253510671 : Int) * 1099511627776 = (107253510671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P03AtanRatio) = q11EdgeS002G018082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P03AtanH0 : Rat := ((1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G018082P03AtanH1 : Rat := ((1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G018082P03AtanH2 : Rat := ((19002564518516625279126789680660153834083450816349003964835287264759039637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G018082P03AtanH3 : Rat := ((8976636637610109755523407252447656205838964118239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G018082P03AtanH4 : Rat := ((3298663543950390671781959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G018082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P03AtanP1 : Rat := ((2875828887759950962225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G018082P03AtanP2 : Rat := ((8270391791674636629317727052136703376950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G018082P03AtanP3 : Rat := ((23784231627590698323881112408293323962906257821257409355065140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G018082P03AtanP4 : Rat := ((68399380387799206163489614067157225492961031331096001324818871474884704670523687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G018082P03AtanP5 : Rat := ((196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G018082P03AtanP6 : Rat := ((565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G018082P03AtanH6_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 6 0 = q11EdgeS002G018082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P03AtanH5_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 5 1 = q11EdgeS002G018082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2875828887759950962225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH6)) = q11EdgeS002G018082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P03AtanDown ^ 2) 5 0 q11EdgeS002G018082P03AtanH6 q11EdgeS002G018082P03AtanH5 q11EdgeS002G018082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd43a197be545d14 : q11EdgeS002G018082P03AtanH4 = N3.frac (3298663543950390671781959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanH4_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 4 2 = q11EdgeS002G018082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH4 = N3.frac (3298663543950390671781959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd43a197be545d14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2875828887759950962225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2875828887759950962225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH5) = N3.frac (-2875828887759950962225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2875828887759950962225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298663543950390671781959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH5)) = N3.frac (3298663543950390671781959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298663543950390671781959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298663543950390671781959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH5)) = q11EdgeS002G018082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P03AtanDown ^ 2) 4 1 q11EdgeS002G018082P03AtanH5 q11EdgeS002G018082P03AtanH4 q11EdgeS002G018082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9cf52eff3cff289 : q11EdgeS002G018082P03AtanH3 = N3.frac (8976636637610109755523407252447656205838964118239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanH3_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 3 3 = q11EdgeS002G018082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH3 = N3.frac (8976636637610109755523407252447656205838964118239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9cf52eff3cff289
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P03AtanH4 = N3.frac (3298663543950390671781959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd43a197be545d14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2875828887759950962225 : Int) * (3298663543950390671781959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9486391910693150123127521426334996897445498775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH4) = N3.frac (-9486391910693150123127521426334996897445498775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9486391910693150123127521426334996897445498775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8976636637610109755523407252447656205838964118239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH4)) = N3.frac (8976636637610109755523407252447656205838964118239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8976636637610109755523407252447656205838964118239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8976636637610109755523407252447656205838964118239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH4)) = q11EdgeS002G018082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P03AtanDown ^ 2) 3 2 q11EdgeS002G018082P03AtanH4 q11EdgeS002G018082P03AtanH3 q11EdgeS002G018082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a06261ed8b85d50 : q11EdgeS002G018082P03AtanH2 = N3.frac (19002564518516625279126789680660153834083450816349003964835287264759039637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanH2_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 2 4 = q11EdgeS002G018082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH2 = N3.frac (19002564518516625279126789680660153834083450816349003964835287264759039637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9a06261ed8b85d50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P03AtanH3 = N3.frac (8976636637610109755523407252447656205838964118239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9cf52eff3cff289
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2875828887759950962225 : Int) * (8976636637610109755523407252447656205838964118239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-25815270957363507928470713914352144022204650901461513215045976722521775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH3) = N3.frac (-25815270957363507928470713914352144022204650901461513215045976722521775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-25815270957363507928470713914352144022204650901461513215045976722521775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19002564518516625279126789680660153834083450816349003964835287264759039637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH3)) = N3.frac (19002564518516625279126789680660153834083450816349003964835287264759039637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19002564518516625279126789680660153834083450816349003964835287264759039637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19002564518516625279126789680660153834083450816349003964835287264759039637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH3)) = q11EdgeS002G018082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P03AtanDown ^ 2) 2 3 q11EdgeS002G018082P03AtanH3 q11EdgeS002G018082P03AtanH2 q11EdgeS002G018082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f4654cbb12b1331 : q11EdgeS002G018082P03AtanH1 = N3.frac (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanH1_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 1 5 = q11EdgeS002G018082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH1 = N3.frac (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1f4654cbb12b1331
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P03AtanH2 = N3.frac (19002564518516625279126789680660153834083450816349003964835287264759039637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9a06261ed8b85d50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2875828887759950962225 : Int) * (19002564518516625279126789680660153834083450816349003964835287264759039637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-10929624796774474911611322621949627730302775481145687784916747727486835980590102904781012942465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH2) = N3.frac (-10929624796774474911611322621949627730302775481145687784916747727486835980590102904781012942465) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-10929624796774474911611322621949627730302775481145687784916747727486835980590102904781012942465 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH2)) = N3.frac (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH2)) = q11EdgeS002G018082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P03AtanDown ^ 2) 1 4 q11EdgeS002G018082P03AtanH2 q11EdgeS002G018082P03AtanH1 q11EdgeS002G018082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f23523379ad23111 : q11EdgeS002G018082P03AtanH0 = N3.frac (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanH0_exact : hsum (-q11EdgeS002G018082P03AtanDown ^ 2) 0 6 = q11EdgeS002G018082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge8 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (-2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P03AtanH0 = N3.frac (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f23523379ad23111
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P03AtanH1 = N3.frac (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1f4654cbb12b1331
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2875828887759950962225 : Int) * (1916464927147484232249521545054482163180731383364115210096984078080844244704284768405001182691711 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-5511425199869505029936386217982591068161417524024290041759795594772916485976321024756581886783778836544485789981616975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH1) = N3.frac (-5511425199869505029936386217982591068161417524024290041759795594772916485976321024756581886783778836544485789981616975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-5511425199869505029936386217982591068161417524024290041759795594772916485976321024756581886783778836544485789981616975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH1)) = N3.frac (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P03AtanDown ^ 2)) * q11EdgeS002G018082P03AtanH1)) = q11EdgeS002G018082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P03AtanDown ^ 2) 0 5 q11EdgeS002G018082P03AtanH1 q11EdgeS002G018082P03AtanH0 q11EdgeS002G018082P03AtanH1_exact hBridge33
theorem q11EdgeS002G018082P03AtanP0_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98277f1075f5f888 : q11EdgeS002G018082P03AtanP1 = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanP1_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP1 = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98277f1075f5f888
  have hBridge2 : q11EdgeS002G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge10 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2875828887759950962225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03AtanP0 * (q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2875828887759950962225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2875828887759950962225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P03AtanP0 * (q11EdgeS002G018082P03AtanDown ^ 2)) = q11EdgeS002G018082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03AtanDown ^ 2) 0 q11EdgeS002G018082P03AtanP0 q11EdgeS002G018082P03AtanP1 q11EdgeS002G018082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_304807543c5edcff : q11EdgeS002G018082P03AtanP2 = N3.frac (8270391791674636629317727052136703376950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanP2_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP2 = N3.frac (8270391791674636629317727052136703376950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_304807543c5edcff
  have hBridge2 : q11EdgeS002G018082P03AtanP1 = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98277f1075f5f888
  have hBridge3 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge10 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2875828887759950962225 : Int) * (2875828887759950962225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8270391791674636629317727052136703376950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03AtanP1 * (q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (8270391791674636629317727052136703376950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8270391791674636629317727052136703376950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8270391791674636629317727052136703376950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P03AtanP1 * (q11EdgeS002G018082P03AtanDown ^ 2)) = q11EdgeS002G018082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03AtanDown ^ 2) 1 q11EdgeS002G018082P03AtanP1 q11EdgeS002G018082P03AtanP2 q11EdgeS002G018082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ecb821b9c75f212 : q11EdgeS002G018082P03AtanP3 = N3.frac (23784231627590698323881112408293323962906257821257409355065140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanP3_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP3 = N3.frac (23784231627590698323881112408293323962906257821257409355065140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3ecb821b9c75f212
  have hBridge2 : q11EdgeS002G018082P03AtanP2 = N3.frac (8270391791674636629317727052136703376950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_304807543c5edcff
  have hBridge3 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge10 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8270391791674636629317727052136703376950625 : Int) * (2875828887759950962225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23784231627590698323881112408293323962906257821257409355065140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03AtanP2 * (q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (23784231627590698323881112408293323962906257821257409355065140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23784231627590698323881112408293323962906257821257409355065140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23784231627590698323881112408293323962906257821257409355065140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P03AtanP2 * (q11EdgeS002G018082P03AtanDown ^ 2)) = q11EdgeS002G018082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03AtanDown ^ 2) 2 q11EdgeS002G018082P03AtanP2 q11EdgeS002G018082P03AtanP3 q11EdgeS002G018082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_90212f199b438bac : q11EdgeS002G018082P03AtanP4 = N3.frac (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanP4_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP4 = N3.frac (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_90212f199b438bac
  have hBridge2 : q11EdgeS002G018082P03AtanP3 = N3.frac (23784231627590698323881112408293323962906257821257409355065140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3ecb821b9c75f212
  have hBridge3 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge10 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23784231627590698323881112408293323962906257821257409355065140625 : Int) * (2875828887759950962225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03AtanP3 * (q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P03AtanP3 * (q11EdgeS002G018082P03AtanDown ^ 2)) = q11EdgeS002G018082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03AtanDown ^ 2) 3 q11EdgeS002G018082P03AtanP3 q11EdgeS002G018082P03AtanP4 q11EdgeS002G018082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d9efe89ffd0e2bf : q11EdgeS002G018082P03AtanP5 = N3.frac (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanP5_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP5 = N3.frac (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d9efe89ffd0e2bf
  have hBridge2 : q11EdgeS002G018082P03AtanP4 = N3.frac (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_90212f199b438bac
  have hBridge3 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge10 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68399380387799206163489614067157225492961031331096001324818871474884704670523687890625 : Int) * (2875828887759950962225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03AtanP4 * (q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P03AtanP4 * (q11EdgeS002G018082P03AtanDown ^ 2)) = q11EdgeS002G018082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03AtanDown ^ 2) 4 q11EdgeS002G018082P03AtanP4 q11EdgeS002G018082P03AtanP5 q11EdgeS002G018082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_131a2ffca0049380 : q11EdgeS002G018082P03AtanP6 = N3.frac (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanP6_exact : (q11EdgeS002G018082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P03AtanP6 = N3.frac (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_131a2ffca0049380
  have hBridge2 : q11EdgeS002G018082P03AtanP5 = N3.frac (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d9efe89ffd0e2bf
  have hBridge3 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53626755335 : Int) * (53626755335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2875828887759950962225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P03AtanDown ^ 2) = (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanDown) := pow_two q11EdgeS002G018082P03AtanDown
  have hBridge10 : (q11EdgeS002G018082P03AtanDown ^ 2) = N3.frac (2875828887759950962225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196704914024114394381933677232847389917560178351014977704599159400859704837133075288930899691511049306640625 : Int) * (2875828887759950962225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P03AtanP5 * (q11EdgeS002G018082P03AtanDown ^ 2)) = N3.frac (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P03AtanP5 * (q11EdgeS002G018082P03AtanDown ^ 2)) = q11EdgeS002G018082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P03AtanDown ^ 2) 5 q11EdgeS002G018082P03AtanP5 q11EdgeS002G018082P03AtanP6 q11EdgeS002G018082P03AtanP5_exact hBridge19
def q11EdgeS002G018082P03AtanSeries : QI := ⟨((367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Rat) / (9009 * 2 ^ 507)), ((367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G018082P03AtanShifted : QI := ⟨((367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Rat) / (9009 * 2 ^ 507)), ((367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G018082P03AtanPositive : QI := ⟨((530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G018082P03AtanValue : QI := ⟨((1620193570247 : Rat) / 1099511627776), ((1620193570249 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4c270412eb296a44 : q11EdgeS002G018082P03AtanSeries.lo = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9aa5bd50cb7b6baa : q11EdgeS002G018082P03AtanSeries.hi = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanSeries_exact : atser q11EdgeS002G018082P03AtanRatio = q11EdgeS002G018082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P03AtanRatio q11EdgeS002G018082P03AtanDown q11EdgeS002G018082P03AtanUp q11EdgeS002G018082P03AtanH0 q11EdgeS002G018082P03AtanP6 q11EdgeS002G018082P03AtanSeries
    q11EdgeS002G018082P03AtanDown_exact q11EdgeS002G018082P03AtanUp_exact q11EdgeS002G018082P03AtanH0_exact q11EdgeS002G018082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03AtanDown = N3.frac (53626755335) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082P03AtanUp = N3.frac (107253510671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P03AtanH0 = N3.frac (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f23523379ad23111
  have hBridge7 : q11EdgeS002G018082P03AtanP6 = N3.frac (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_131a2ffca0049380
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53626755335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53626755335 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (53626755335 : Int) * (1742046353622618436993063600303586968414735178599659200575082913470333335523467964012688955049871999664511078836106286257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (93420293587949049842687134785574690078071376231581451863621662698012541565011480656819055427916298449075937707140768377159611931095 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanH0) = N3.frac (93420293587949049842687134785574690078071376231581451863621662698012541565011480656819055427916298449075937707140768377159611931095) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53626755335 : Int) * (565689674114885678643087010768380381356707058807150519614743661472907004799530415362262120155943271387817207887535337051025390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) = N3.frac (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) / (13 : Rat)) = N3.frac (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((93420293587949049842687134785574690078071376231581451863621662698012541565011480656819055427916298449075937707140768377159611931095 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanH0) - ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) / (13 : Rat))) = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((93420293587949049842687134785574690078071376231581451863621662698012541565011480656819055427916298449075937707140768377159611931095 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (30336101749294856970088261915592445065230124803918517863897976792549649677592088307522956109741141860853979307087689716202099033919677734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (367049166231985445488876767312368832227524320190970103581867160030431877387565227607751362679398927573724472529114557420080121904301718980351981698564485715 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanH0) + ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) / (13 : Rat))) = N3.frac (367049166231985445488876767312368832227524320190970103581867160030431877387565227607751362679398927573724472529114557420080121904301718980351981698564485715) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((107253510671 : Int) * 549755813888 - (53626755335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G018082P03AtanUp - q11EdgeS002G018082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((367049166231985445488876767312368832227524320190970103581867160030431877387565227607751362679398927573724472529114557420080121904301718980351981698564485715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanH0) + ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P03AtanUp - q11EdgeS002G018082P03AtanDown)) = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P03AtanSeries.lo = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c270412eb296a44
  have hBridge52 : q11EdgeS002G018082P03AtanSeries.hi = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9aa5bd50cb7b6baa
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanH0) - ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) / (13 : Rat))) = q11EdgeS002G018082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanH0) + ((q11EdgeS002G018082P03AtanDown * q11EdgeS002G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P03AtanUp - q11EdgeS002G018082P03AtanDown)) = q11EdgeS002G018082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_52d521ecd087a026 : q11EdgeS002G018082P03AtanShifted.lo = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81b08fa9ad85d929 : q11EdgeS002G018082P03AtanShifted.hi = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanShifted_exact : atanS q11EdgeS002G018082P03AtanReduced = q11EdgeS002G018082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P03AtanReduced q11EdgeS002G018082P03AtanRatio q11EdgeS002G018082P03AtanIndex q11EdgeS002G018082P03AtanSeries q11EdgeS002G018082P03AtanShifted
    q11EdgeS002G018082P03AtanIndex_exact q11EdgeS002G018082P03AtanRatio_exact q11EdgeS002G018082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03AtanSeries.lo = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c270412eb296a44
  have hBridge5 : q11EdgeS002G018082P03AtanSeries.hi = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9aa5bd50cb7b6baa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P03AtanSeries.lo) = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P03AtanSeries.hi) = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P03AtanShifted.lo = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52d521ecd087a026
  have hBridge17 : q11EdgeS002G018082P03AtanShifted.hi = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81b08fa9ad85d929
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P03AtanSeries.lo) = q11EdgeS002G018082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P03AtanSeries.hi) = q11EdgeS002G018082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28edfff1e0248c11 : q11EdgeS002G018082P03AtanPositive.lo = N3.frac (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7edc671d706cedb7 : q11EdgeS002G018082P03AtanPositive.hi = N3.frac (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P03AtanPositive_exact : atanP q11EdgeS002G018082P03AtanMagnitude = q11EdgeS002G018082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P03AtanMagnitude q11EdgeS002G018082P03AtanReduced q11EdgeS002G018082P03AtanShifted q11EdgeS002G018082P03AtanPositive
    q11EdgeS002G018082P03AtanReduced_exact q11EdgeS002G018082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03AtanMagnitude = N3.frac (11568740825097401933) (1128490173437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1128490173437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128490173437499999 rfl
  have hInt7 : (1 : Int) * 1128490173437500000 < (11568740825097401933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10440250651659901932 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P03AtanShifted.lo = N3.frac (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52d521ecd087a026
  have hBridge24 : q11EdgeS002G018082P03AtanShifted.hi = N3.frac (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81b08fa9ad85d929
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (367049166235418530534017975077568638067759505157826685694570861824632334546899330878628714787756329634576401138511393457979627796106539636222917753535722067 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P03AtanShifted.hi) = N3.frac (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (367049166231943399651852244640608289896509309062109694628888928964672514791730753793298220045004700756556371306495413804760498366355062871090969025224641965 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P03AtanShifted.lo) = N3.frac (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P03AtanPositive.lo = N3.frac (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28edfff1e0248c11
  have hBridge46 : q11EdgeS002G018082P03AtanPositive.hi = N3.frac (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7edc671d706cedb7
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P03AtanShifted.hi) = q11EdgeS002G018082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P03AtanShifted.lo) = q11EdgeS002G018082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P03AtanValue_exact : atanI q11EdgeS002G018082P03AtanArgument = q11EdgeS002G018082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P03AtanArgument q11EdgeS002G018082P03AtanMagnitude q11EdgeS002G018082P03AtanPositive q11EdgeS002G018082P03AtanValue
    q11EdgeS002G018082P03AtanMagnitude_exact q11EdgeS002G018082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03AtanArgument = N3.frac (11568740825097401933) (1128490173437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1128490173437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128490173437499999 rfl
  have hInt7 : (0 : Int) * 1128490173437500000 ≤ (11568740825097401933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11568740825097401933 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P03AtanPositive.lo = N3.frac (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28edfff1e0248c11
  have hBridge10 : q11EdgeS002G018082P03AtanPositive.hi = N3.frac (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7edc671d706cedb7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620193570247 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162750967671788724984464362059821976452361787890004396339640389065154462572856597502290115616170085907404713683842439894356841443965778991532966122056785742201263275114496 rfl
  have hInt13 : (530458671212241047243028830876920067492120294113993312180013791447025075619162015170018616468755229220010077125257396575073151718290794066237988269137354243634427971976221 : Int) * 1099511627776 < ((1620193570247 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197234090757609982375750798813222954728298956651035284915913467565437204563492438935007006719817103445284960843808789106156320961086485486218946781418414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P03AtanPositive.lo) = N3.frac (1620193570247) 1099511627776 := root129_rdn_cert (1620193570247 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620193570249 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167159795211210101334595819101163824963531693537985521948322558257638465740940319857889661474364450355323237986876196005379362688219165163995277933496127210190240871350271 rfl
  have hInt17 : (530458671212572461551675921318465897944056772225460453250719830771151613037125020152379881569302051313934007598541639663447616310044448309721918210068014898260431188837347 : Int) * 1099511627776 ≤ (1620193570249 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192825263218188606025619341771881106217129051003054159307231298372953201395408716579407460861622738997366436540775032995133799716833099313756634969979072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G018082P03AtanPositive.hi) = N3.frac (1620193570249) 1099511627776 := root129_rup_cert (1620193570249 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P03AtanValue.lo = N3.frac (1620193570247) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082P03AtanValue.hi = N3.frac (1620193570249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620193570247 : Int) * 1099511627776 = (1620193570247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P03AtanPositive.lo) = q11EdgeS002G018082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620193570249 : Int) * 1099511627776 = (1620193570249 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P03AtanPositive.hi) = q11EdgeS002G018082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P03 : EV := ⟨⟨((-548478418357 : Rat) / 1099511627776), ((-274239209175 : Rat) / 549755813888)⟩, ⟨((1262075282537 : Rat) / 2199023255552), ((78879705159 : Rat) / 137438953472)⟩, ⟨((1620193570247 : Rat) / 1099511627776), ((1620193570249 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082P03AtU_exact : edge q11EdgeS002G018082P03U q11EdgeS002G018082Y = q11EdgeS002G018082P03 := by
  refine q11Edge082_exact q11EdgeS002G018082P03U q11EdgeS002G018082Y q11EdgeS002G018082P03LogArgument q11EdgeS002G018082P03AtanArgument q11EdgeS002G018082P03LogValue q11EdgeS002G018082P03AtanValue q11EdgeS002G018082P03
    q11EdgeS002G018082P03LogArgument_exact q11EdgeS002G018082P03AtanArgument_exact q11EdgeS002G018082P03LogValue_exact q11EdgeS002G018082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P03U = N3.frac (34706222475292205799) (19643151799158661250) := rfl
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
  have hInt17 : 0 < (19643151799158661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19643151799158661249 rfl
  have hInt18 : (0 : Int) * 19643151799158661250 ≤ (34706222475292205799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34706222475292205799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P03LogValue.lo = N3.frac (1262075282537) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082P03LogValue.hi = N3.frac (78879705159) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1262075282537 : Int) * (2199023255552 : Int) = (1262075282537 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) = N3.frac (1262075282537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78879705159 : Int) * (137438953472 : Int) = (78879705159 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) = N3.frac (78879705159) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P03AtanValue.lo = N3.frac (1620193570247) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082P03AtanValue.hi = N3.frac (1620193570249) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1262075282537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936947973015 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) - (1 : Rat)) = N3.frac (-936947973015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8639149523737601063310589952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34706222475292205799 : Int) * (-936947973015 : Int) * (8639149523737601063310589952000 : Int) = (-6503584959846533628640255702797 : Int) * 19643151799158661250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) - (1 : Rat))) = N3.frac (-6503584959846533628640255702797) (8639149523737601063310589952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1620193570247 : Int) * (1079893690467200132913823744 : Int) = (274255878463553905457109375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.lo) = N3.frac (274255878463553905457109375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8639149523737601063310589952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8639149523737601063310589952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6503584959846533628640255702797 : Int) * 1079893690467200132913823744 + (274255878463553905457109375 : Int) * 8639149523737601063310589952000) * (8639149523737601063310589952000 : Int) = (-4309537932138102384983380702797 : Int) * 8639149523737601063310589952000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.lo)) = N3.frac (-4309537932138102384983380702797) (8639149523737601063310589952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78879705159 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-58559248313 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) - (1 : Rat)) = N3.frac (-58559248313) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19643151799158661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2699734226168000332284559360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34706222475292205799 : Int) * (-58559248313 : Int) * (2699734226168000332284559360000 : Int) = (-2032370299936857786617139567087 : Int) * 19643151799158661250 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2032370299936857786617139567087) (2699734226168000332284559360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1620193570249 : Int) * (1079893690467200132913823744 : Int) = (274255878463892452509140625 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.hi) = N3.frac (274255878463892452509140625) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2699734226168000332284559360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2699734226168000332284559360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2032370299936857786617139567087 : Int) * 1079893690467200132913823744 + (274255878463892452509140625 : Int) * 2699734226168000332284559360000) * (2699734226168000332284559360000 : Int) = (-1346730603777126655344288004587 : Int) * 2699734226168000332284559360000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.hi)) = N3.frac (-1346730603777126655344288004587) (2699734226168000332284559360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8639149523737601063310589952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-548478418357 : Int) * 8639149523737601063310589952000 ≤ (-4309537932138102384983380702797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1647280949209063881700202774528 rfl
  have hInt80 : (-4309537932138102384983380702797 : Int) * 1099511627776 < ((-548478418357 : Int)+1) * 8639149523737601063310589952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6991868574528537181610387177471 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.lo))) = N3.frac (-548478418357) 1099511627776 := root129_rdn_cert (-548478418357 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2699734226168000332284559360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-548478418350 : Int)-1) * 2699734226168000332284559360000 < (-1346730603777126655344288004587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1941915126160926604569490751487 rfl
  have hInt84 : (-1346730603777126655344288004587 : Int) * 1099511627776 ≤ (-548478418350 : Int) * 2699734226168000332284559360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757819100007073727715068608512 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.hi))) = N3.frac (-548478418350) 1099511627776 := root129_rup_cert (-548478418350 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P03.g.lo = N3.frac (-548478418357) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-548478418357 : Int) * 1099511627776 = (-548478418357 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.lo))) = q11EdgeS002G018082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P03.g.hi = N3.frac (-274239209175) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-548478418350 : Int) * 549755813888 = (-274239209175 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P03AtanValue.hi))) = q11EdgeS002G018082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P03.l.lo = N3.frac (1262075282537) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1262075282537 : Int) * 2199023255552 = (1262075282537 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.lo) = q11EdgeS002G018082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P03.l.hi = N3.frac (78879705159) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78879705159 : Int) * 137438953472 = (78879705159 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P03LogValue.hi) = q11EdgeS002G018082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P03.a.lo = N3.frac (1620193570247) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620193570247 : Int) * 1099511627776 = (1620193570247 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082P03AtanValue.lo = q11EdgeS002G018082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P03.a.hi = N3.frac (1620193570249) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620193570249 : Int) * 1099511627776 = (1620193570249 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082P03AtanValue.hi = q11EdgeS002G018082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P03_exact : edge (q11EdgeS002G018082X - pinnedEdge 3) q11EdgeS002G018082Y = q11EdgeS002G018082P03 := by
  rw [q11EdgeS002G018082P03U_exact]
  exact q11EdgeS002G018082P03AtU_exact

end Li2Lean.P0.Q11Data
end
