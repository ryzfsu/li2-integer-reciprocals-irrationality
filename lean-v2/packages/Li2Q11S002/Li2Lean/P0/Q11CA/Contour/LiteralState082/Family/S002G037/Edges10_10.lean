/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082F01U : Rat := ((19587112612372998351949 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082F01LogArgument : Rat := ((384725568912307834789672573132132670072098601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082F01AtanArgument : Rat := ((19587112612372998351949 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082F01U_exact : q11EdgeS002G037082X + frequencyEdge 1 = q11EdgeS002G037082F01U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 2 + (3 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (19587112612372998351949 : Int) * 5040830206232774005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G037082X + frequencyEdge 1) = N3.frac (19587112612372998351949) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082F01U = N3.frac (19587112612372998351949) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19587112612372998351949 : Int) * 5040830206232774005000 = (19587112612372998351949 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X + frequencyEdge 1) = q11EdgeS002G037082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082F01LogArgument_exact : q11EdgeS002G037082F01U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082F01LogArgument := by
  have hBridge1 : q11EdgeS002G037082F01U = N3.frac (19587112612372998351949) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19587112612372998351949 : Int) * (19587112612372998351949 : Int) * (25409969168068750907205373797403740025000000 : Int) = (383654980489781383991570073132132670072098601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082F01U * q11EdgeS002G037082F01U) = N3.frac (383654980489781383991570073132132670072098601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01U ^ 2) = (q11EdgeS002G037082F01U * q11EdgeS002G037082F01U) := pow_two q11EdgeS002G037082F01U
  have hBridge8 : (q11EdgeS002G037082F01U ^ 2) = N3.frac (383654980489781383991570073132132670072098601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383654980489781383991570073132132670072098601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (384725568912307834789672573132132670072098601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082F01U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (384725568912307834789672573132132670072098601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082F01LogArgument = N3.frac (384725568912307834789672573132132670072098601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384725568912307834789672573132132670072098601 : Int) * 25409969168068750907205373797403740025000000 = (384725568912307834789672573132132670072098601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082F01U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082F01AtanArgument_exact : q11EdgeS002G037082F01U / q11EdgeS002G037082Y = q11EdgeS002G037082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G037082F01U = N3.frac (19587112612372998351949) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19587112612372998351949 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (19587112612372998351949 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082F01U / q11EdgeS002G037082Y) = N3.frac (19587112612372998351949) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082F01AtanArgument = N3.frac (19587112612372998351949) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19587112612372998351949 : Int) * 1034692428950000000000 = (19587112612372998351949 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082F01U / q11EdgeS002G037082Y) = q11EdgeS002G037082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082F01LogK : Int := 4
def q11EdgeS002G037082F01LogDown : Rat := ((1040463276745 : Rat) / 1099511627776)
def q11EdgeS002G037082F01LogUp : Rat := ((520231638373 : Rat) / 549755813888)
def q11EdgeS002G037082F01LogY : Rat := ((-59048351031 : Rat) / 2139974904521)
theorem q11EdgeS002G037082F01LogK_exact : logRed q11EdgeS002G037082F01LogArgument = q11EdgeS002G037082F01LogK := by
  have hBridge1 : q11EdgeS002G037082F01LogArgument = N3.frac (384725568912307834789672573132132670072098601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8196198747564163526989520731996160556138599 : Int) * 384725568912307834789672573132132670072098601 + (124096460142010827096579973994855824174791398 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082F01LogArgument.num = (384725568912307834789672573132132670072098601 : Int) ∧ q11EdgeS002G037082F01LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-8196198747564163526989520731996160556138599) (124096460142010827096579973994855824174791398) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384725568912307834789672573132132670072098601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384725568912307834789672573132132670072098601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384725568912307834789672573132132670072098601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406559506689100014515285980758459840400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384725568912307834789672573132132670072098601 : Int) * 1 * (406559506689100014515285980758459840400000000 : Int) = (384725568912307834789672573132132670072098601 : Int) * 25409969168068750907205373797403740025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082F01LogArgument / pow2z (4 : Int)) = N3.frac (384725568912307834789672573132132670072098601) (406559506689100014515285980758459840400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (406559506689100014515285980758459840400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406559506689100014515285980758459840399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384725568912307834789672573132132670072098601 : Int) * 3 ≤ (4 : Int) * 406559506689100014515285980758459840400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472061320019476553692126203637441351383704197 rfl
  have hBridge42 : (q11EdgeS002G037082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (406559506689100014515285980758459840400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406559506689100014515285980758459840399999999 rfl
  have hInt45 : (2 : Int) * 406559506689100014515285980758459840400000000 ≤ (384725568912307834789672573132132670072098601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341057693358723475338445757879478329416295803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G037082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384725568912307834789672573132132670072098601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G037082F01LogDown_exact : rdn (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK) = q11EdgeS002G037082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogArgument = N3.frac (384725568912307834789672573132132670072098601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406559506689100014515285980758459840400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384725568912307834789672573132132670072098601 : Int) * 1 * (406559506689100014515285980758459840400000000 : Int) = (384725568912307834789672573132132670072098601 : Int) * 25409969168068750907205373797403740025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK) = N3.frac (384725568912307834789672573132132670072098601) (406559506689100014515285980758459840400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406559506689100014515285980758459840400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1040463276745 : Int) * 406559506689100014515285980758459840400000000 ≤ (384725568912307834789672573132132670072098601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247502152789459047865448879288560567882341376 rfl
  have hInt18 : (384725568912307834789672573132132670072098601 : Int) * 1099511627776 < ((1040463276745 : Int)+1) * 406559506689100014515285980758459840400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159057353899640966649837101469899272517658623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK)) = N3.frac (1040463276745) 1099511627776 := root129_rdn_cert (1040463276745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F01LogDown = N3.frac (1040463276745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040463276745 : Int) * 1099511627776 = (1040463276745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK)) = q11EdgeS002G037082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F01LogUp_exact : rup (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK) = q11EdgeS002G037082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogArgument = N3.frac (384725568912307834789672573132132670072098601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406559506689100014515285980758459840400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384725568912307834789672573132132670072098601 : Int) * 1 * (406559506689100014515285980758459840400000000 : Int) = (384725568912307834789672573132132670072098601 : Int) * 25409969168068750907205373797403740025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK) = N3.frac (384725568912307834789672573132132670072098601) (406559506689100014515285980758459840400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406559506689100014515285980758459840400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1040463276746 : Int)-1) * 406559506689100014515285980758459840400000000 < (384725568912307834789672573132132670072098601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247502152789459047865448879288560567882341375 rfl
  have hInt18 : (384725568912307834789672573132132670072098601 : Int) * 1099511627776 ≤ (1040463276746 : Int) * 406559506689100014515285980758459840400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159057353899640966649837101469899272517658624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK)) = N3.frac (1040463276746) 1099511627776 := root129_rup_cert (1040463276746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F01LogUp = N3.frac (520231638373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040463276746 : Int) * 549755813888 = (520231638373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082F01LogArgument / pow2z q11EdgeS002G037082F01LogK)) = q11EdgeS002G037082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F01LogY_exact : logCoordinate q11EdgeS002G037082F01LogDown = q11EdgeS002G037082F01LogY := by
  have hBridge1 : q11EdgeS002G037082F01LogDown = N3.frac (1040463276745) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1040463276745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-59048351031 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082F01LogDown - (1 : Rat)) = N3.frac (-59048351031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1040463276745 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2139974904521 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082F01LogDown + (1 : Rat)) = N3.frac (2139974904521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59048351031 : Int) * 1099511627776 * (2139974904521 : Int) = (-59048351031 : Int) * 1099511627776 * (2139974904521 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082F01LogDown - (1 : Rat)) / (q11EdgeS002G037082F01LogDown + (1 : Rat))) = N3.frac (-59048351031) (2139974904521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082F01LogDown = ((q11EdgeS002G037082F01LogDown - (1 : Rat)) / (q11EdgeS002G037082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082F01LogDown = N3.frac (-59048351031) (2139974904521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt23 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59048351031 : Int) * 2139974904521 = (-59048351031 : Int) * 2139974904521 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082F01LogDown = q11EdgeS002G037082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082F01LogH0 : Rat := ((775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092 : Rat) / 775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385)
def q11EdgeS002G037082F01LogH1 : Rat := ((169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561 : Rat) / 507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955)
def q11EdgeS002G037082F01LogH2 : Rat := ((7399102939781545096885303644012087930003933676508006293673074853328574271072 : Rat) / 36975394131297240061871863255836757835092959443427922649097808862192112601585)
def q11EdgeS002G037082F01LogH3 : Rat := ((230825971070027540102508422096251237224683527568791 : Rat) / 1614824934799739184752958751586403253061074887421037)
def q11EdgeS002G037082F01LogH4 : Rat := ((50405798881611615517500500 : Rat) / 453369766605986643557704659)
def q11EdgeS002G037082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F01LogP1 : Rat := ((3486707759480198762961 : Rat) / 4579492591979663066239441)
def q11EdgeS002G037082F01LogP2 : Rat := ((12157131000019427586587231880747274665487521 : Rat) / 20971752399996612788999464306316925364429543992481)
def q11EdgeS002G037082F01LogP3 : Rat := ((42388362990785006584256499722980191759111571755014641664182509681 : Rat) / 96039984756616207952913930534640929441799894658254344543111191849849643121)
def q11EdgeS002G037082F01LogP4 : Rat := ((147795834151633367430310019234362596394701103451926741506248247572418446409148606725441 : Rat) / 439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361)
def q11EdgeS002G037082F01LogP5 : Rat := ((515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801 : Rat) / 2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201)
def q11EdgeS002G037082F01LogP6 : Rat := ((1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761 : Rat) / 9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641)
theorem q11EdgeS002G037082F01LogH6_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 6 0 = q11EdgeS002G037082F01LogH6 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082F01LogH5_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 5 1 = q11EdgeS002G037082F01LogH5 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3486707759480198762961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4579492591979663066239441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH6)) = q11EdgeS002G037082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 5 0 q11EdgeS002G037082F01LogH6 q11EdgeS002G037082F01LogH5 q11EdgeS002G037082F01LogH6_exact hBridge32
theorem q11EdgeS002G037082F01LogH4_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 4 2 = q11EdgeS002G037082F01LogH4 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH4 = N3.frac (50405798881611615517500500) (453369766605986643557704659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50374418511776293728633851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3486707759480198762961 : Int) * (1 : Int) * (50374418511776293728633851 : Int) = (3486707759480198762961 : Int) * 4579492591979663066239441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH5) = N3.frac (3486707759480198762961) (50374418511776293728633851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50374418511776293728633851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453369766605986643557704659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50374418511776293728633851 + (3486707759480198762961 : Int) * 9) * (453369766605986643557704659 : Int) = (50405798881611615517500500 : Int) * 9 * 50374418511776293728633851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH5)) = N3.frac (50405798881611615517500500) (453369766605986643557704659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453369766605986643557704659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453369766605986643557704659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50405798881611615517500500 : Int) * 453369766605986643557704659 = (50405798881611615517500500 : Int) * 453369766605986643557704659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH5)) = q11EdgeS002G037082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 4 1 q11EdgeS002G037082F01LogH5 q11EdgeS002G037082F01LogH4 q11EdgeS002G037082F01LogH5_exact hBridge32
theorem q11EdgeS002G037082F01LogH3_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 3 3 = q11EdgeS002G037082F01LogH3 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH3 = N3.frac (230825971070027540102508422096251237224683527568791) (1614824934799739184752958751586403253061074887421037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F01LogH4 = N3.frac (50405798881611615517500500) (453369766605986643557704659) := rfl
  have hInt19 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453369766605986643557704659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230689276399962740678994107369486179008724983917291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3486707759480198762961 : Int) * (50405798881611615517500500 : Int) * (230689276399962740678994107369486179008724983917291 : Int) = (19527810009257060502044960966436887994077664500 : Int) * 4579492591979663066239441 * 453369766605986643557704659 := rfl
  have hBridge23 : ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH4) = N3.frac (19527810009257060502044960966436887994077664500) (230689276399962740678994107369486179008724983917291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230689276399962740678994107369486179008724983917291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1614824934799739184752958751586403253061074887421037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230689276399962740678994107369486179008724983917291 + (19527810009257060502044960966436887994077664500 : Int) * 7) * (1614824934799739184752958751586403253061074887421037 : Int) = (230825971070027540102508422096251237224683527568791 : Int) * 7 * 230689276399962740678994107369486179008724983917291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH4)) = N3.frac (230825971070027540102508422096251237224683527568791) (1614824934799739184752958751586403253061074887421037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1614824934799739184752958751586403253061074887421037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1614824934799739184752958751586403253061074887421037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230825971070027540102508422096251237224683527568791 : Int) * 1614824934799739184752958751586403253061074887421037 = (230825971070027540102508422096251237224683527568791 : Int) * 1614824934799739184752958751586403253061074887421037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH4)) = q11EdgeS002G037082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 3 2 q11EdgeS002G037082F01LogH4 q11EdgeS002G037082F01LogH3 q11EdgeS002G037082F01LogH4_exact hBridge32
theorem q11EdgeS002G037082F01LogH2_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 2 4 = q11EdgeS002G037082F01LogH2 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH2 = N3.frac (7399102939781545096885303644012087930003933676508006293673074853328574271072) (36975394131297240061871863255836757835092959443427922649097808862192112601585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F01LogH3 = N3.frac (230825971070027540102508422096251237224683527568791) (1614824934799739184752958751586403253061074887421037) := rfl
  have hInt19 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1614824934799739184752958751586403253061074887421037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7395078826259448012374372651167351567018591888685584529819561772438422520317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3486707759480198762961 : Int) * (230825971070027540102508422096251237224683527568791 : Int) * (7395078826259448012374372651167351567018591888685584529819561772438422520317 : Int) = (804822704419416902186198568947272597068357564484352770702616178030350151 : Int) * 4579492591979663066239441 * 1614824934799739184752958751586403253061074887421037 := rfl
  have hBridge23 : ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH3) = N3.frac (804822704419416902186198568947272597068357564484352770702616178030350151) (7395078826259448012374372651167351567018591888685584529819561772438422520317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7395078826259448012374372651167351567018591888685584529819561772438422520317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36975394131297240061871863255836757835092959443427922649097808862192112601585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7395078826259448012374372651167351567018591888685584529819561772438422520317 + (804822704419416902186198568947272597068357564484352770702616178030350151 : Int) * 5) * (36975394131297240061871863255836757835092959443427922649097808862192112601585 : Int) = (7399102939781545096885303644012087930003933676508006293673074853328574271072 : Int) * 5 * 7395078826259448012374372651167351567018591888685584529819561772438422520317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH3)) = N3.frac (7399102939781545096885303644012087930003933676508006293673074853328574271072) (36975394131297240061871863255836757835092959443427922649097808862192112601585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36975394131297240061871863255836757835092959443427922649097808862192112601585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36975394131297240061871863255836757835092959443427922649097808862192112601585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7399102939781545096885303644012087930003933676508006293673074853328574271072 : Int) * 36975394131297240061871863255836757835092959443427922649097808862192112601585 = (7399102939781545096885303644012087930003933676508006293673074853328574271072 : Int) * 36975394131297240061871863255836757835092959443427922649097808862192112601585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH3)) = q11EdgeS002G037082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 2 3 q11EdgeS002G037082F01LogH3 q11EdgeS002G037082F01LogH2 q11EdgeS002G037082F01LogH3_exact hBridge32
theorem q11EdgeS002G037082F01LogH1_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 1 5 = q11EdgeS002G037082F01LogH1 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH1 = N3.frac (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561) (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F01LogH2 = N3.frac (7399102939781545096885303644012087930003933676508006293673074853328574271072) (36975394131297240061871863255836757835092959443427922649097808862192112601585) := rfl
  have hInt19 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36975394131297240061871863255836757835092959443427922649097808862192112601585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169328543509804020072169065474012931725269848953509155590219254073262746468435967320793139193046113985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3486707759480198762961 : Int) * (7399102939781545096885303644012087930003933676508006293673074853328574271072 : Int) * (169328543509804020072169065474012931725269848953509155590219254073262746468435967320793139193046113985 : Int) = (25798509633329063133022591379749478579290434589320509677093776068922739912876049525890586687364192 : Int) * 4579492591979663066239441 * 36975394131297240061871863255836757835092959443427922649097808862192112601585 := rfl
  have hBridge23 : ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH2) = N3.frac (25798509633329063133022591379749478579290434589320509677093776068922739912876049525890586687364192) (169328543509804020072169065474012931725269848953509155590219254073262746468435967320793139193046113985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169328543509804020072169065474012931725269848953509155590219254073262746468435967320793139193046113985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169328543509804020072169065474012931725269848953509155590219254073262746468435967320793139193046113985 + (25798509633329063133022591379749478579290434589320509677093776068922739912876049525890586687364192 : Int) * 3) * (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 : Int) = (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561 : Int) * 3 * 169328543509804020072169065474012931725269848953509155590219254073262746468435967320793139193046113985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH2)) = N3.frac (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561) (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561 : Int) * 507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 = (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561 : Int) * 507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH2)) = q11EdgeS002G037082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 1 4 q11EdgeS002G037082F01LogH2 q11EdgeS002G037082F01LogH1 q11EdgeS002G037082F01LogH2_exact hBridge32
theorem q11EdgeS002G037082F01LogH0_exact : hsum (q11EdgeS002G037082F01LogY ^ 2) 0 6 = q11EdgeS002G037082F01LogH0 := by
  have hBridge1 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt2 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge6 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge8 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F01LogH0 = N3.frac (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092) (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F01LogH1 = N3.frac (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561) (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955) := rfl
  have hInt19 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3486707759480198762961 : Int) * (169405939038704007261568133248152180161007720257277117119250535401469514688174595469370810953108206561 : Int) * (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) = (196889667382759595262644731497038885907644059744113571182519260782681453294815142008185304599301009189165785655856487995707 : Int) * 4579492591979663066239441 * 507985630529412060216507196422038795175809546860527466770657762219788239405307901962379417579138341955 := rfl
  have hBridge23 : ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH1) = N3.frac (196889667382759595262644731497038885907644059744113571182519260782681453294815142008185304599301009189165785655856487995707) (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 + (196889667382759595262644731497038885907644059744113571182519260782681453294815142008185304599301009189165785655856487995707 : Int) * 1) * (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) = (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092 : Int) * 1 * 775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH1)) = N3.frac (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092) (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092 : Int) * 775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 = (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092 : Int) * 775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F01LogY ^ 2) * q11EdgeS002G037082F01LogH1)) = q11EdgeS002G037082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 0 5 q11EdgeS002G037082F01LogH1 q11EdgeS002G037082F01LogH0 q11EdgeS002G037082F01LogH1_exact hBridge32
theorem q11EdgeS002G037082F01LogP0_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F01LogP0 := by
  have hBridge1 : q11EdgeS002G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082F01LogP1_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F01LogP1 := by
  have hBridge1 : q11EdgeS002G037082F01LogP1 = N3.frac (3486707759480198762961) (4579492591979663066239441) := rfl
  have hBridge2 : q11EdgeS002G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt4 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge8 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge10 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3486707759480198762961 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 1 * 4579492591979663066239441 := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogP0 * (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3486707759480198762961 : Int) * 4579492591979663066239441 = (3486707759480198762961 : Int) * 4579492591979663066239441 := rfl
  have hBridge19 : (q11EdgeS002G037082F01LogP0 * (q11EdgeS002G037082F01LogY ^ 2)) = q11EdgeS002G037082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 0 q11EdgeS002G037082F01LogP0 q11EdgeS002G037082F01LogP1 q11EdgeS002G037082F01LogP0_exact hBridge19
theorem q11EdgeS002G037082F01LogP2_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F01LogP2 := by
  have hBridge1 : q11EdgeS002G037082F01LogP2 = N3.frac (12157131000019427586587231880747274665487521) (20971752399996612788999464306316925364429543992481) := rfl
  have hBridge2 : q11EdgeS002G037082F01LogP1 = N3.frac (3486707759480198762961) (4579492591979663066239441) := rfl
  have hBridge3 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt4 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge8 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge10 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge9.trans hBridge8
  have hInt11 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20971752399996612788999464306316925364429543992481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3486707759480198762961 : Int) * (3486707759480198762961 : Int) * (20971752399996612788999464306316925364429543992481 : Int) = (12157131000019427586587231880747274665487521 : Int) * 4579492591979663066239441 * 4579492591979663066239441 := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogP1 * (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (12157131000019427586587231880747274665487521) (20971752399996612788999464306316925364429543992481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20971752399996612788999464306316925364429543992481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20971752399996612788999464306316925364429543992481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12157131000019427586587231880747274665487521 : Int) * 20971752399996612788999464306316925364429543992481 = (12157131000019427586587231880747274665487521 : Int) * 20971752399996612788999464306316925364429543992481 := rfl
  have hBridge19 : (q11EdgeS002G037082F01LogP1 * (q11EdgeS002G037082F01LogY ^ 2)) = q11EdgeS002G037082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 1 q11EdgeS002G037082F01LogP1 q11EdgeS002G037082F01LogP2 q11EdgeS002G037082F01LogP1_exact hBridge19
theorem q11EdgeS002G037082F01LogP3_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F01LogP3 := by
  have hBridge1 : q11EdgeS002G037082F01LogP3 = N3.frac (42388362990785006584256499722980191759111571755014641664182509681) (96039984756616207952913930534640929441799894658254344543111191849849643121) := rfl
  have hBridge2 : q11EdgeS002G037082F01LogP2 = N3.frac (12157131000019427586587231880747274665487521) (20971752399996612788999464306316925364429543992481) := rfl
  have hBridge3 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt4 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge8 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge10 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge9.trans hBridge8
  have hInt11 : (20971752399996612788999464306316925364429543992481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96039984756616207952913930534640929441799894658254344543111191849849643121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12157131000019427586587231880747274665487521 : Int) * (3486707759480198762961 : Int) * (96039984756616207952913930534640929441799894658254344543111191849849643121 : Int) = (42388362990785006584256499722980191759111571755014641664182509681 : Int) * 20971752399996612788999464306316925364429543992481 * 4579492591979663066239441 := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogP2 * (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (42388362990785006584256499722980191759111571755014641664182509681) (96039984756616207952913930534640929441799894658254344543111191849849643121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96039984756616207952913930534640929441799894658254344543111191849849643121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96039984756616207952913930534640929441799894658254344543111191849849643121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42388362990785006584256499722980191759111571755014641664182509681 : Int) * 96039984756616207952913930534640929441799894658254344543111191849849643121 = (42388362990785006584256499722980191759111571755014641664182509681 : Int) * 96039984756616207952913930534640929441799894658254344543111191849849643121 := rfl
  have hBridge19 : (q11EdgeS002G037082F01LogP2 * (q11EdgeS002G037082F01LogY ^ 2)) = q11EdgeS002G037082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 2 q11EdgeS002G037082F01LogP2 q11EdgeS002G037082F01LogP3 q11EdgeS002G037082F01LogP2_exact hBridge19
theorem q11EdgeS002G037082F01LogP4_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F01LogP4 := by
  have hBridge1 : q11EdgeS002G037082F01LogP4 = N3.frac (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441) (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361) := rfl
  have hBridge2 : q11EdgeS002G037082F01LogP3 = N3.frac (42388362990785006584256499722980191759111571755014641664182509681) (96039984756616207952913930534640929441799894658254344543111191849849643121) := rfl
  have hBridge3 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt4 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge8 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge10 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge9.trans hBridge8
  have hInt11 : (96039984756616207952913930534640929441799894658254344543111191849849643121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42388362990785006584256499722980191759111571755014641664182509681 : Int) * (3486707759480198762961 : Int) * (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 : Int) = (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441 : Int) * 96039984756616207952913930534640929441799894658254344543111191849849643121 * 4579492591979663066239441 := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogP3 * (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441) (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441 : Int) * 439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 = (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441 : Int) * 439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 := rfl
  have hBridge19 : (q11EdgeS002G037082F01LogP3 * (q11EdgeS002G037082F01LogY ^ 2)) = q11EdgeS002G037082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 3 q11EdgeS002G037082F01LogP3 q11EdgeS002G037082F01LogP4 q11EdgeS002G037082F01LogP3_exact hBridge19
theorem q11EdgeS002G037082F01LogP5_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F01LogP5 := by
  have hBridge1 : q11EdgeS002G037082F01LogP5 = N3.frac (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801) (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201) := rfl
  have hBridge2 : q11EdgeS002G037082F01LogP4 = N3.frac (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441) (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361) := rfl
  have hBridge3 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt4 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge8 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge10 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge9.trans hBridge8
  have hInt11 : (439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147795834151633367430310019234362596394701103451926741506248247572418446409148606725441 : Int) * (3486707759480198762961 : Int) * (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 : Int) = (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801 : Int) * 439814398726763688499140429802630991494207399879244559974595465125357783034898616417644517384535361 * 4579492591979663066239441 := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogP4 * (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801) (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801 : Int) * 2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 = (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801 : Int) * 2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 := rfl
  have hBridge19 : (q11EdgeS002G037082F01LogP4 * (q11EdgeS002G037082F01LogY ^ 2)) = q11EdgeS002G037082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 4 q11EdgeS002G037082F01LogP4 q11EdgeS002G037082F01LogP5 q11EdgeS002G037082F01LogP4_exact hBridge19
theorem q11EdgeS002G037082F01LogP6_exact : (q11EdgeS002G037082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F01LogP6 := by
  have hBridge1 : q11EdgeS002G037082F01LogP6 = N3.frac (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761) (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641) := rfl
  have hBridge2 : q11EdgeS002G037082F01LogP5 = N3.frac (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801) (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201) := rfl
  have hBridge3 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hInt4 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge8 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge10 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge9.trans hBridge8
  have hInt11 : (2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515320881755348621472963295777536962881854799023758241482380019994200333825953544882365350819492453167190801 : Int) * (3486707759480198762961 : Int) * (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 : Int) = (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761 : Int) * 2014126780815204067322562918927776094017632742810581666920668350186794125791784901160766385520777107689691784629747357373201 * 4579492591979663066239441 := rfl
  have hBridge15 : (q11EdgeS002G037082F01LogP5 * (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761) (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761 : Int) * 9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 = (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761 : Int) * 9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 := rfl
  have hBridge19 : (q11EdgeS002G037082F01LogP5 * (q11EdgeS002G037082F01LogY ^ 2)) = q11EdgeS002G037082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01LogY ^ 2) 5 q11EdgeS002G037082F01LogP5 q11EdgeS002G037082F01LogP6 q11EdgeS002G037082F01LogP5_exact hBridge19
def q11EdgeS002G037082F01LogPositive : QI := ⟨((1493900229901 : Rat) / 549755813888), ((746950114951 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082F01LogPositive_exact : logPos q11EdgeS002G037082F01LogArgument q11EdgeS002G037082F01LogK = q11EdgeS002G037082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082F01LogArgument q11EdgeS002G037082F01LogK q11EdgeS002G037082F01LogDown q11EdgeS002G037082F01LogUp q11EdgeS002G037082F01LogY q11EdgeS002G037082F01LogH0 q11EdgeS002G037082F01LogP6 q11EdgeS002G037082F01LogPositive
    q11EdgeS002G037082F01LogDown_exact q11EdgeS002G037082F01LogUp_exact q11EdgeS002G037082F01LogY_exact q11EdgeS002G037082F01LogH0_exact q11EdgeS002G037082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01LogDown = N3.frac (1040463276745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082F01LogUp = N3.frac (520231638373) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G037082F01LogY = N3.frac (-59048351031) (2139974904521) := rfl
  have hBridge7 : q11EdgeS002G037082F01LogH0 = N3.frac (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092) (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385) := rfl
  have hBridge8 : q11EdgeS002G037082F01LogP6 = N3.frac (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761) (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1040463276745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040463276744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2139974904521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139974904520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59048351031 : Int) * 1 < (0 : Int) * 2139974904521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59048351030 rfl
  have hBridge16 : q11EdgeS002G037082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082F01LogY) = N3.frac (59048351031) (2139974904521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59048351031) (2139974904521))
  have hInt18 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59048351031 : Int) * (775635700281236325514449368518690835082696250041818055335639834082698419883132002088903243730098487469720502868108589076678092 : Int) * (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) = (-45800009102381947971645787974967936914525578086416620960892643447901774180968208455055384005569405308314211236813918262825820151803312852 : Int) * 2139974904521 * 775438810613853565919186723787193796196788605982073941764457314821915738429837186946895058425499186460531337082452732588682385 := rfl
  have hBridge22 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0) = N3.frac (-45800009102381947971645787974967936914525578086416620960892643447901774180968208455055384005569405308314211236813918262825820151803312852) (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45800009102381947971645787974967936914525578086416620960892643447901774180968208455055384005569405308314211236813918262825820151803312852 : Int) * (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) = (-91600018204763895943291575949935873829051156172833241921785286895803548361936416910110768011138810616628422473627836525651640303606625704 : Int) * 1 * 1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) = N3.frac (-91600018204763895943291575949935873829051156172833241921785286895803548361936416910110768011138810616628422473627836525651640303606625704) (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19738440885554880264894534972540531776304249744162022918499780593576079534002034758515098135248172084660811536250495159186712469718237833582489802342456018817961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59048351031 : Int) * (1796773317038552028186625294386363682728788932294843134001240055509321039430659827212534147503845978627157353696885208151658721761 : Int) * (19738440885554880264894534972540531776304249744162022918499780593576079534002034758515098135248172084660811536250495159186712469718237833582489802342456018817961 : Int) = (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * 2139974904521 * 9223678672051073584345139420895149963879144917757871246675110389078818384728109119952442808531622565895210226922871723060120662986950134891062620641 := rfl
  have hBridge32 : ((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) = N3.frac (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591) (19738440885554880264894534972540531776304249744162022918499780593576079534002034758515098135248172084660811536250495159186712469718237833582489802342456018817961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2139974904521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59048351031 : Int) * (-59048351031 : Int) * (4579492591979663066239441 : Int) = (3486707759480198762961 : Int) * 2139974904521 * 2139974904521 := rfl
  have hBridge37 : (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) = N3.frac (3486707759480198762961) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082F01LogY ^ 2) = (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogY) := pow_two q11EdgeS002G037082F01LogY
  have hBridge39 : (q11EdgeS002G037082F01LogY ^ 2) = N3.frac (3486707759480198762961) (4579492591979663066239441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4579492591979663066239441 - (3486707759480198762961 : Int) * 1) * (4579492591979663066239441 : Int) = (4576005884220182867476480 : Int) * 1 * 4579492591979663066239441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2)) = N3.frac (4576005884220182867476480) (4579492591979663066239441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19738440885554880264894534972540531776304249744162022918499780593576079534002034758515098135248172084660811536250495159186712469718237833582489802342456018817961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4579492591979663066239441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19723412544835159970322281171091072266290040481017520122179495833209895181932219520280772969019422079846738935563581059173511298583753272585132406690688354222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4576005884220182867476480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * 4579492591979663066239441 * (19723412544835159970322281171091072266290040481017520122179495833209895181932219520280772969019422079846738935563581059173511298583753272585132406690688354222080 : Int) = (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * 19738440885554880264894534972540531776304249744162022918499780593576079534002034758515098135248172084660811536250495159186712469718237833582489802342456018817961 * (4576005884220182867476480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))) = N3.frac (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591) (19723412544835159970322281171091072266290040481017520122179495833209895181932219520280772969019422079846738935563581059173511298583753272585132406690688354222080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19723412544835159970322281171091072266290040481017520122179495833209895181932219520280772969019422079846738935563581059173511298583753272585132406690688354222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * (9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 : Int) = (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * 1 * 19723412544835159970322281171091072266290040481017520122179495833209895181932219520280772969019422079846738935563581059173511298583753272585132406690688354222080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2)))) = N3.frac (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591) (9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G037082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G037082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((520231638373 : Int) * 1099511627776 - (1040463276745 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G037082F01LogUp - q11EdgeS002G037082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1040463276745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1040463276745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1040463276745 : Int) = (1 : Int) * 1099511627776 * (1040463276745 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082F01LogUp - q11EdgeS002G037082F01LogDown) / q11EdgeS002G037082F01LogDown) = N3.frac (1) (1040463276745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-91600018204763895943291575949935873829051156172833241921785286895803548361936416910110768011138810616628422473627836525651640303606625704 : Int) * 9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 - (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * 1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585) * (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 : Int) = (-41916222229967545941818297240730149642373145976523011429034797568191325367136816813976024413735816231316789186980422010588500802690531596946599129890643897734699 : Int) * 1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 * 9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) = N3.frac (-41916222229967545941818297240730149642373145976523011429034797568191325367136816813976024413735816231316789186980422010588500802690531596946599129890643897734699) (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41916222229967545941818297240730149642373145976523011429034797568191325367136816813976024413735816231316789186980422010588500802690531596946599129890643897734699 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080) * (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 : Int) = (196786199419679364965457499923804095869324020422230638159842101024337035368955821494755045743661189823622804190210100230383622927419478029822013919897431896867867704087082569669 : Int) * 759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogK : Rat) * L2.lo)) = N3.frac (196786199419679364965457499923804095869324020422230638159842101024337035368955821494755045743661189823622804190210100230383622927419478029822013919897431896867867704087082569669) (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (151870276595230731771481565017401256450433311703834904940782117915716192900878090306161951861449550014819889803839574155636036999094900198905519531518300327510016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-91600018204763895943291575949935873829051156172833241921785286895803548361936416910110768011138810616628422473627836525651640303606625704 : Int) * 9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 + (106096501547626673520320856762189716477399440843653589767585394387012314228775393861195522584881429768534110890766703342250646887456286485591 : Int) * 1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585) * (151870276595230731771481565017401256450433311703834904940782117915716192900878090306161951861449550014819889803839574155636036999094900198905519531518300327510016 : Int) = (-8383244445993509185095887200479128384048746807029159018303056735653734508585733215675225604500881115338535741781736365246849545102491856447999901844475155790737 : Int) * 1659419594705259086127786988838470843538746230013309372964956656557409170464698044594256980151514338137638724007950253125961132005569562585 * 9861706272417579985161140585545536133145020240508760061089747916604947590966109760140386484509711039923369467781790529586755649291876636292566203345344177111040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) = N3.frac (-8383244445993509185095887200479128384048746807029159018303056735653734508585733215675225604500881115338535741781736365246849545102491856447999901844475155790737) (151870276595230731771481565017401256450433311703834904940782117915716192900878090306161951861449550014819889803839574155636036999094900198905519531518300327510016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (151870276595230731771481565017401256450433311703834904940782117915716192900878090306161951861449550014819889803839574155636036999094900198905519531518300327510016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1040463276745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8383244445993509185095887200479128384048746807029159018303056735653734508585733215675225604500881115338535741781736365246849545102491856447999901844475155790737 : Int) * 1040463276745 + (1 : Int) * 151870276595230731771481565017401256450433311703834904940782117915716192900878090306161951861449550014819889803839574155636036999094900198905519531518300327510016) * (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 : Int) = (-41916222229237725469584328158901171019106781786861794019720036840343321590585976661811764018761943284809622047693834454327450528080556579593618948720042316409301 : Int) * 151870276595230731771481565017401256450433311703834904940782117915716192900878090306161951861449550014819889803839574155636036999094900198905519531518300327510016 * 1040463276745 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogUp - q11EdgeS002G037082F01LogDown) / q11EdgeS002G037082F01LogDown)) = N3.frac (-41916222229237725469584328158901171019106781786861794019720036840343321590585976661811764018761943284809622047693834454327450528080556579593618948720042316409301) (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41916222229237725469584328158901171019106781786861794019720036840343321590585976661811764018761943284809622047693834454327450528080556579593618948720042316409301 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080) * (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 : Int) = (196786199419748966069742871190525210338727859103452527897765096301925374399733417254192471762661380058057924408154777445631487466631396526951997909722918994160148701423505109051 : Int) * 759351382976153658857407825087006282252166558519174524703910589578580964504390451530809759307247750074099449019197870778180184995474500994527597657591501637550080 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogUp - q11EdgeS002G037082F01LogDown) / q11EdgeS002G037082F01LogDown)) + ((q11EdgeS002G037082F01LogK : Rat) * L2.hi)) = N3.frac (196786199419748966069742871190525210338727859103452527897765096301925374399733417254192471762661380058057924408154777445631487466631396526951997909722918994160148701423505109051) (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987800459802 : Int) * 72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 ≤ (196786199419679364965457499923804095869324020422230638159842101024337035368955821494755045743661189823622804190210100230383622927419478029822013919897431896867867704087082569669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53521133946200756303134746011161344347454857954947197256915615933351261706562651920489446554881108892991349646709007345331961063885316867804526270066454095008044231679115526144 rfl
  have hInt115 : (196786199419679364965457499923804095869324020422230638159842101024337035368955821494755045743661189823622804190210100230383622927419478029822013919897431896867867704087082569669 : Int) * 1099511627776 < ((2987800459802 : Int)+1) * 72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18896257160991632122445071292210684218158560482931842956088552536896098952501684048559030551904450768311164335987322799376690001509513930776367976758907312991955768320884473855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogK : Rat) * L2.lo))) = N3.frac (2987800459802) 1099511627776 := root129_rdn_cert (2987800459802 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987800459804 : Int)-1) * 72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 < (196786199419748966069742871190525210338727859103452527897765096301925374399733417254192471762661380058057924408154777445631487466631396526951997909722918994160148701423505109051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57630966306824058574586557190830532475034589903570732046627066829532377538257512117915638165513627926288765716090944017467996997722766979063972539162254108370710800117400600575 rfl
  have hInt119 : (196786199419748966069742871190525210338727859103452527897765096301925374399733417254192471762661380058057924408154777445631487466631396526951997909722918994160148701423505109051 : Int) * 1099511627776 ≤ (2987800459804 : Int) * 72417391107192388425579817303372028565613418437879040213004168470247360659064335969048477106785559661302513982696330144708651065394830798580894246825361408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14786424800368329850993260112541496090578828534308308166377101640714983120806823851132838941271931735013748266605386127240654067672063819516921707663107299629289199882599399424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogUp - q11EdgeS002G037082F01LogDown) / q11EdgeS002G037082F01LogDown)) + ((q11EdgeS002G037082F01LogK : Rat) * L2.hi))) = N3.frac (2987800459804) 1099511627776 := root129_rup_cert (2987800459804 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082F01LogPositive.lo = N3.frac (1493900229901) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G037082F01LogPositive.hi = N3.frac (746950114951) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987800459802 : Int) * 549755813888 = (1493900229901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogK : Rat) * L2.lo))) = q11EdgeS002G037082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987800459804 : Int) * 274877906944 = (746950114951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082F01LogY * q11EdgeS002G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F01LogY) * q11EdgeS002G037082F01LogP6) / ((1 : Rat) - (q11EdgeS002G037082F01LogY ^ 2))))) + ((q11EdgeS002G037082F01LogUp - q11EdgeS002G037082F01LogDown) / q11EdgeS002G037082F01LogDown)) + ((q11EdgeS002G037082F01LogK : Rat) * L2.hi))) = q11EdgeS002G037082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082F01LogValue : QI := ⟨((1493900229901 : Rat) / 549755813888), ((746950114951 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082F01LogValue_exact : logI q11EdgeS002G037082F01LogArgument = q11EdgeS002G037082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082F01LogArgument q11EdgeS002G037082F01LogK q11EdgeS002G037082F01LogPositive q11EdgeS002G037082F01LogValue q11EdgeS002G037082F01LogK_exact q11EdgeS002G037082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01LogArgument = N3.frac (384725568912307834789672573132132670072098601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (384725568912307834789672573132132670072098601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384725568912307834789672573132132670072098600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F01LogPositive.lo = N3.frac (1493900229901) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G037082F01LogPositive.hi = N3.frac (746950114951) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G037082F01LogValue.lo = N3.frac (1493900229901) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G037082F01LogValue.hi = N3.frac (746950114951) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1493900229901 : Int) * 549755813888 = (1493900229901 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G037082F01LogPositive.lo = q11EdgeS002G037082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746950114951 : Int) * 274877906944 = (746950114951 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G037082F01LogPositive.hi = q11EdgeS002G037082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082F01AtanMagnitude : Rat := ((19587112612372998351949 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082F01AtanReduced : Rat := ((1034692428950000000000 : Rat) / 19587112612372998351949)
def q11EdgeS002G037082F01AtanRatio : Rat := ((1034692428950000000000 : Rat) / 19587112612372998351949)
def q11EdgeS002G037082F01AtanDown : Rat := ((58081881659 : Rat) / 1099511627776)
def q11EdgeS002G037082F01AtanUp : Rat := ((14520470415 : Rat) / 274877906944)
def q11EdgeS002G037082F01AtanIndex : Nat := 0
theorem q11EdgeS002G037082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082F01AtanArgument = q11EdgeS002G037082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082F01AtanArgument = N3.frac (19587112612372998351949) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (19587112612372998351949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19587112612372998351949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082F01AtanMagnitude = N3.frac (19587112612372998351949) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19587112612372998351949 : Int) * 1034692428950000000000 = (19587112612372998351949 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082F01AtanArgument = q11EdgeS002G037082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082F01AtanMagnitude = q11EdgeS002G037082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G037082F01AtanMagnitude = N3.frac (19587112612372998351949) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (19587112612372998351949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18552420183422998351948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (19587112612372998351949 : Int) = (1034692428950000000000 : Int) * 1 * (19587112612372998351949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082F01AtanMagnitude) = N3.frac (1034692428950000000000) (19587112612372998351949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082F01AtanReduced = N3.frac (1034692428950000000000) (19587112612372998351949) := rfl
  have hInt14 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 19587112612372998351949 = (1034692428950000000000 : Int) * 19587112612372998351949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082F01AtanMagnitude) = q11EdgeS002G037082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082F01AtanIndex_exact : atIdx q11EdgeS002G037082F01AtanReduced = q11EdgeS002G037082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G037082F01AtanReduced = N3.frac (1034692428950000000000) (19587112612372998351949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19587112612372998351949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19587112612372998351948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 19587112612372998351949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11309573180772998351948 rfl
  have hBridge13 : q11EdgeS002G037082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082F01AtanIndex]
theorem q11EdgeS002G037082F01AtanRatio_exact : (q11EdgeS002G037082F01AtanReduced - (q11EdgeS002G037082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082F01AtanReduced * ((q11EdgeS002G037082F01AtanIndex : Rat) / 4)) = q11EdgeS002G037082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G037082F01AtanReduced = N3.frac (1034692428950000000000) (19587112612372998351949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 19587112612372998351949) * (19587112612372998351949 : Int) = (1034692428950000000000 : Int) * 19587112612372998351949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082F01AtanReduced - ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (19587112612372998351949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19587112612372998351949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082F01AtanReduced * ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082F01AtanReduced * ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (19587112612372998351949 : Int) = (1034692428950000000000 : Int) * 19587112612372998351949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F01AtanReduced - ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F01AtanReduced * ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (19587112612372998351949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082F01AtanRatio = N3.frac (1034692428950000000000) (19587112612372998351949) := rfl
  have hInt35 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19587112612372998351949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 19587112612372998351949 = (1034692428950000000000 : Int) * 19587112612372998351949 := rfl
  have hBridge38 : ((q11EdgeS002G037082F01AtanReduced - ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F01AtanReduced * ((q11EdgeS002G037082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082F01AtanDown_exact : rdn q11EdgeS002G037082F01AtanRatio = q11EdgeS002G037082F01AtanDown := by
  have hBridge1 : q11EdgeS002G037082F01AtanRatio = N3.frac (1034692428950000000000) (19587112612372998351949) := rfl
  have hInt2 : 0 < (19587112612372998351949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58081881659 : Int) * 19587112612372998351949 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8962897070296149996609 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((58081881659 : Int)+1) * 19587112612372998351949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10624215542076848355339 rfl
  have hBridge5 : (rdn q11EdgeS002G037082F01AtanRatio) = N3.frac (58081881659) 1099511627776 := root129_rdn_cert (58081881659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58081881659 : Int) * 1099511627776 = (58081881659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082F01AtanRatio) = q11EdgeS002G037082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082F01AtanUp_exact : rup q11EdgeS002G037082F01AtanRatio = q11EdgeS002G037082F01AtanUp := by
  have hBridge1 : q11EdgeS002G037082F01AtanRatio = N3.frac (1034692428950000000000) (19587112612372998351949) := rfl
  have hInt2 : 0 < (19587112612372998351949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58081881660 : Int)-1) * 19587112612372998351949 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8962897070296149996608 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (58081881660 : Int) * 19587112612372998351949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10624215542076848355340 rfl
  have hBridge5 : (rup q11EdgeS002G037082F01AtanRatio) = N3.frac (58081881660) 1099511627776 := root129_rup_cert (58081881660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F01AtanUp = N3.frac (14520470415) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58081881660 : Int) * 274877906944 = (14520470415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082F01AtanRatio) = q11EdgeS002G037082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082F01AtanH0 : Rat := ((8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G037082F01AtanH1 : Rat := ((2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G037082F01AtanH2 : Rat := ((1221989761105422208901865172919950533850434016261764786098551608328654992493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G037082F01AtanH3 : Rat := ((144375348639776409288321956634786043867626394767055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G037082F01AtanH4 : Rat := ((13267822470967470196437407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F01AtanP1 : Rat := ((3373504977050080592281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082F01AtanP2 : Rat := ((11380535830181664783624630630797215756782961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082F01AtanP3 : Rat := ((38392294264614616936553959340971578045220319646602333330048924041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082F01AtanP4 : Rat := ((129516595782048674058211614422215814634006128447835702437771014368253889227680059927521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082F01AtanP5 : Rat := ((436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082F01AtanP6 : Rat := ((1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082F01AtanH6_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 6 0 = q11EdgeS002G037082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082F01AtanH5_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 5 1 = q11EdgeS002G037082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3373504977050080592281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH6)) = q11EdgeS002G037082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F01AtanDown ^ 2) 5 0 q11EdgeS002G037082F01AtanH6 q11EdgeS002G037082F01AtanH5 q11EdgeS002G037082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f761d9ec75f9975 : q11EdgeS002G037082F01AtanH4 = N3.frac (13267822470967470196437407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanH4_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 4 2 = q11EdgeS002G037082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH4 = N3.frac (13267822470967470196437407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f761d9ec75f9975
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3373504977050080592281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3373504977050080592281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH5) = N3.frac (-3373504977050080592281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3373504977050080592281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267822470967470196437407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH5)) = N3.frac (13267822470967470196437407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267822470967470196437407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267822470967470196437407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH5)) = q11EdgeS002G037082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F01AtanDown ^ 2) 4 1 q11EdgeS002G037082F01AtanH5 q11EdgeS002G037082F01AtanH4 q11EdgeS002G037082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26f1edcd09a180dc : q11EdgeS002G037082F01AtanH3 = N3.frac (144375348639776409288321956634786043867626394767055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanH3_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 3 3 = q11EdgeS002G037082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH3 = N3.frac (144375348639776409288321956634786043867626394767055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26f1edcd09a180dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F01AtanH4 = N3.frac (13267822470967470196437407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f761d9ec75f9975
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3373504977050080592281 : Int) * (13267822470967470196437407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-44759065140425659120405972017996439758703855367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH4) = N3.frac (-44759065140425659120405972017996439758703855367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-44759065140425659120405972017996439758703855367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144375348639776409288321956634786043867626394767055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH4)) = N3.frac (144375348639776409288321956634786043867626394767055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144375348639776409288321956634786043867626394767055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144375348639776409288321956634786043867626394767055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH4)) = q11EdgeS002G037082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F01AtanDown ^ 2) 3 2 q11EdgeS002G037082F01AtanH4 q11EdgeS002G037082F01AtanH3 q11EdgeS002G037082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01e38adc5e2374d7 : q11EdgeS002G037082F01AtanH2 = N3.frac (1221989761105422208901865172919950533850434016261764786098551608328654992493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanH2_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 2 4 = q11EdgeS002G037082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH2 = N3.frac (1221989761105422208901865172919950533850434016261764786098551608328654992493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01e38adc5e2374d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F01AtanH3 = N3.frac (144375348639776409288321956634786043867626394767055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26f1edcd09a180dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3373504977050080592281 : Int) * (144375348639776409288321956634786043867626394767055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-487050957199626299871999018978399523602464854607830375944297833426102455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH3) = N3.frac (-487050957199626299871999018978399523602464854607830375944297833426102455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-487050957199626299871999018978399523602464854607830375944297833426102455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221989761105422208901865172919950533850434016261764786098551608328654992493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH3)) = N3.frac (1221989761105422208901865172919950533850434016261764786098551608328654992493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221989761105422208901865172919950533850434016261764786098551608328654992493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221989761105422208901865172919950533850434016261764786098551608328654992493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH3)) = q11EdgeS002G037082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F01AtanDown ^ 2) 2 3 q11EdgeS002G037082F01AtanH3 q11EdgeS002G037082F01AtanH2 q11EdgeS002G037082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c8078560a806491f : q11EdgeS002G037082F01AtanH1 = N3.frac (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanH1_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 1 5 = q11EdgeS002G037082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH1 = N3.frac (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8078560a806491f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F01AtanH2 = N3.frac (1221989761105422208901865172919950533850434016261764786098551608328654992493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01e38adc5e2374d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3373504977050080592281 : Int) * (1221989761105422208901865172919950533850434016261764786098551608328654992493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4122388540993380814414253106930795467003683732405614315710103029210197008672377312189157048746533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH2) = N3.frac (-4122388540993380814414253106930795467003683732405614315710103029210197008672377312189157048746533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4122388540993380814414253106930795467003683732405614315710103029210197008672377312189157048746533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH2)) = N3.frac (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH2)) = q11EdgeS002G037082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F01AtanDown ^ 2) 1 4 q11EdgeS002G037082F01AtanH2 q11EdgeS002G037082F01AtanH1 q11EdgeS002G037082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_04246c997ba573c6 : q11EdgeS002G037082F01AtanH0 = N3.frac (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanH0_exact : hsum (-q11EdgeS002G037082F01AtanDown ^ 2) 0 6 = q11EdgeS002G037082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge8 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (-3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F01AtanH0 = N3.frac (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04246c997ba573c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F01AtanH1 = N3.frac (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8078560a806491f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3373504977050080592281 : Int) * (2462942637947657764351835817518901896899120039589528334973122954005453586267967457964332053362998747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8308749247305278159596158556602307606574938763385153204004713193711225522170316512021067809173593580454235694140020871907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH1) = N3.frac (-8308749247305278159596158556602307606574938763385153204004713193711225522170316512021067809173593580454235694140020871907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8308749247305278159596158556602307606574938763385153204004713193711225522170316512021067809173593580454235694140020871907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH1)) = N3.frac (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F01AtanDown ^ 2)) * q11EdgeS002G037082F01AtanH1)) = q11EdgeS002G037082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F01AtanDown ^ 2) 0 5 q11EdgeS002G037082F01AtanH1 q11EdgeS002G037082F01AtanH0 q11EdgeS002G037082F01AtanH1_exact hBridge33
theorem q11EdgeS002G037082F01AtanP0_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_10f44c1bf3c3c620 : q11EdgeS002G037082F01AtanP1 = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanP1_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP1 = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10f44c1bf3c3c620
  have hBridge2 : q11EdgeS002G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge10 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3373504977050080592281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01AtanP0 * (q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3373504977050080592281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3373504977050080592281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F01AtanP0 * (q11EdgeS002G037082F01AtanDown ^ 2)) = q11EdgeS002G037082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01AtanDown ^ 2) 0 q11EdgeS002G037082F01AtanP0 q11EdgeS002G037082F01AtanP1 q11EdgeS002G037082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72b8d524a676e453 : q11EdgeS002G037082F01AtanP2 = N3.frac (11380535830181664783624630630797215756782961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanP2_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP2 = N3.frac (11380535830181664783624630630797215756782961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72b8d524a676e453
  have hBridge2 : q11EdgeS002G037082F01AtanP1 = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10f44c1bf3c3c620
  have hBridge3 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge10 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3373504977050080592281 : Int) * (3373504977050080592281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11380535830181664783624630630797215756782961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01AtanP1 * (q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (11380535830181664783624630630797215756782961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11380535830181664783624630630797215756782961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11380535830181664783624630630797215756782961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F01AtanP1 * (q11EdgeS002G037082F01AtanDown ^ 2)) = q11EdgeS002G037082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01AtanDown ^ 2) 1 q11EdgeS002G037082F01AtanP1 q11EdgeS002G037082F01AtanP2 q11EdgeS002G037082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1a6c93128f7f16e : q11EdgeS002G037082F01AtanP3 = N3.frac (38392294264614616936553959340971578045220319646602333330048924041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanP3_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP3 = N3.frac (38392294264614616936553959340971578045220319646602333330048924041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1a6c93128f7f16e
  have hBridge2 : q11EdgeS002G037082F01AtanP2 = N3.frac (11380535830181664783624630630797215756782961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72b8d524a676e453
  have hBridge3 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge10 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11380535830181664783624630630797215756782961 : Int) * (3373504977050080592281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (38392294264614616936553959340971578045220319646602333330048924041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01AtanP2 * (q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (38392294264614616936553959340971578045220319646602333330048924041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38392294264614616936553959340971578045220319646602333330048924041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (38392294264614616936553959340971578045220319646602333330048924041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F01AtanP2 * (q11EdgeS002G037082F01AtanDown ^ 2)) = q11EdgeS002G037082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01AtanDown ^ 2) 2 q11EdgeS002G037082F01AtanP2 q11EdgeS002G037082F01AtanP3 q11EdgeS002G037082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e560b0977b436f1 : q11EdgeS002G037082F01AtanP4 = N3.frac (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanP4_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP4 = N3.frac (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e560b0977b436f1
  have hBridge2 : q11EdgeS002G037082F01AtanP3 = N3.frac (38392294264614616936553959340971578045220319646602333330048924041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1a6c93128f7f16e
  have hBridge3 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge10 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38392294264614616936553959340971578045220319646602333330048924041 : Int) * (3373504977050080592281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01AtanP3 * (q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F01AtanP3 * (q11EdgeS002G037082F01AtanDown ^ 2)) = q11EdgeS002G037082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01AtanDown ^ 2) 3 q11EdgeS002G037082F01AtanP3 q11EdgeS002G037082F01AtanP4 q11EdgeS002G037082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b85d444aee95e10b : q11EdgeS002G037082F01AtanP5 = N3.frac (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanP5_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP5 = N3.frac (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b85d444aee95e10b
  have hBridge2 : q11EdgeS002G037082F01AtanP4 = N3.frac (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e560b0977b436f1
  have hBridge3 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge10 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129516595782048674058211614422215814634006128447835702437771014368253889227680059927521 : Int) * (3373504977050080592281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01AtanP4 * (q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F01AtanP4 * (q11EdgeS002G037082F01AtanDown ^ 2)) = q11EdgeS002G037082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01AtanDown ^ 2) 4 q11EdgeS002G037082F01AtanP4 q11EdgeS002G037082F01AtanP5 q11EdgeS002G037082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94769e7f42ca86c7 : q11EdgeS002G037082F01AtanP6 = N3.frac (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanP6_exact : (q11EdgeS002G037082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G037082F01AtanP6 = N3.frac (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94769e7f42ca86c7
  have hBridge2 : q11EdgeS002G037082F01AtanP5 = N3.frac (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b85d444aee95e10b
  have hBridge3 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58081881659 : Int) * (58081881659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3373504977050080592281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F01AtanDown ^ 2) = (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanDown) := pow_two q11EdgeS002G037082F01AtanDown
  have hBridge10 : (q11EdgeS002G037082F01AtanDown ^ 2) = N3.frac (3373504977050080592281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436924880481324677018611532956955987557826877368550961208562924948304254054201684145454335832760825612065401 : Int) * (3373504977050080592281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F01AtanP5 * (q11EdgeS002G037082F01AtanDown ^ 2)) = N3.frac (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F01AtanP5 * (q11EdgeS002G037082F01AtanDown ^ 2)) = q11EdgeS002G037082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F01AtanDown ^ 2) 5 q11EdgeS002G037082F01AtanP5 q11EdgeS002G037082F01AtanP6 q11EdgeS002G037082F01AtanP5_exact hBridge19
def q11EdgeS002G037082F01AtanSeries : QI := ⟨((8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Rat) / (45045 * 2 ^ 520)), ((8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082F01AtanShifted : QI := ⟨((8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Rat) / (45045 * 2 ^ 520)), ((8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082F01AtanPositive : QI := ⟨((4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G037082F01AtanValue : QI := ⟨((1669080880033 : Rat) / 1099511627776), ((1669080880035 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_03e910896ddb86bc : q11EdgeS002G037082F01AtanSeries.lo = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7952c5c08dbe799 : q11EdgeS002G037082F01AtanSeries.hi = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanSeries_exact : atser q11EdgeS002G037082F01AtanRatio = q11EdgeS002G037082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082F01AtanRatio q11EdgeS002G037082F01AtanDown q11EdgeS002G037082F01AtanUp q11EdgeS002G037082F01AtanH0 q11EdgeS002G037082F01AtanP6 q11EdgeS002G037082F01AtanSeries
    q11EdgeS002G037082F01AtanDown_exact q11EdgeS002G037082F01AtanUp_exact q11EdgeS002G037082F01AtanH0_exact q11EdgeS002G037082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01AtanDown = N3.frac (58081881659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082F01AtanUp = N3.frac (14520470415) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G037082F01AtanH0 = N3.frac (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04246c997ba573c6
  have hBridge7 : q11EdgeS002G037082F01AtanP6 = N3.frac (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94769e7f42ca86c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58081881659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58081881659 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (58081881659 : Int) * (8939187078323832984998163772433833836945855633389874318754229957219632784766184422879700081306503992344950255191430043675933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (519204806010866831513944070562802943325159088889049169190766428680903344076226141634667952115857042990390442628270490187762741852412847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanH0) = N3.frac (519204806010866831513944070562802943325159088889049169190766428680903344076226141634667952115857042990390442628270490187762741852412847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58081881659 : Int) * (1473968258900760410272013404244443645627020753242920567671098749190838555612390637576098509676680125345275845033067566621787769681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) = N3.frac (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) / (13 : Rat)) = N3.frac (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((519204806010866831513944070562802943325159088889049169190766428680903344076226141634667952115857042990390442628270490187762741852412847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanH0) - ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) / (13 : Rat))) = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((519204806010866831513944070562802943325159088889049169190766428680903344076226141634667952115857042990390442628270490187762741852412847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (85610849982596239574531370544987504133603152242592352891009858785005206994053363285774512245967201392301598145921853346277775649625390180779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8159841243509042768569893934195517154670175221316140775737475229367925570676555688493220083750650731388845158122597419525653691150037349215494275588559320759171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanH0) + ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) / (13 : Rat))) = N3.frac (8159841243509042768569893934195517154670175221316140775737475229367925570676555688493220083750650731388845158122597419525653691150037349215494275588559320759171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14520470415 : Int) * 1099511627776 - (58081881659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G037082F01AtanUp - q11EdgeS002G037082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8159841243509042768569893934195517154670175221316140775737475229367925570676555688493220083750650731388845158122597419525653691150037349215494275588559320759171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanH0) + ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F01AtanUp - q11EdgeS002G037082F01AtanDown)) = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082F01AtanSeries.lo = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e910896ddb86bc
  have hBridge52 : q11EdgeS002G037082F01AtanSeries.hi = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7952c5c08dbe799
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanH0) - ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) / (13 : Rat))) = q11EdgeS002G037082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanH0) + ((q11EdgeS002G037082F01AtanDown * q11EdgeS002G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F01AtanUp - q11EdgeS002G037082F01AtanDown)) = q11EdgeS002G037082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b788e043a6ab44fe : q11EdgeS002G037082F01AtanShifted.lo = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6b9ba47d1953302 : q11EdgeS002G037082F01AtanShifted.hi = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanShifted_exact : atanS q11EdgeS002G037082F01AtanReduced = q11EdgeS002G037082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082F01AtanReduced q11EdgeS002G037082F01AtanRatio q11EdgeS002G037082F01AtanIndex q11EdgeS002G037082F01AtanSeries q11EdgeS002G037082F01AtanShifted
    q11EdgeS002G037082F01AtanIndex_exact q11EdgeS002G037082F01AtanRatio_exact q11EdgeS002G037082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01AtanSeries.lo = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e910896ddb86bc
  have hBridge5 : q11EdgeS002G037082F01AtanSeries.hi = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7952c5c08dbe799
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082F01AtanSeries.lo) = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082F01AtanSeries.hi) = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082F01AtanShifted.lo = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b788e043a6ab44fe
  have hBridge17 : q11EdgeS002G037082F01AtanShifted.hi = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6b9ba47d1953302
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082F01AtanSeries.lo) = q11EdgeS002G037082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082F01AtanSeries.hi) = q11EdgeS002G037082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ecd3e7e53fa75803 : q11EdgeS002G037082F01AtanPositive.lo = N3.frac (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_651a166f7112ce6a : q11EdgeS002G037082F01AtanPositive.hi = N3.frac (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F01AtanPositive_exact : atanP q11EdgeS002G037082F01AtanMagnitude = q11EdgeS002G037082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082F01AtanMagnitude q11EdgeS002G037082F01AtanReduced q11EdgeS002G037082F01AtanShifted q11EdgeS002G037082F01AtanPositive
    q11EdgeS002G037082F01AtanReduced_exact q11EdgeS002G037082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01AtanMagnitude = N3.frac (19587112612372998351949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (19587112612372998351949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18552420183422998351948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082F01AtanShifted.lo = N3.frac (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b788e043a6ab44fe
  have hBridge24 : q11EdgeS002G037082F01AtanShifted.hi = N3.frac (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6b9ba47d1953302
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8159841243649661932018877804258101201886208397558586379073818854858376295922880558468356426108969919801340153963491823638017452478362803279967816400181161737091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F01AtanShifted.hi) = N3.frac (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8159841243509042175286703554803576903167777344552737129867630188202920035978234308407135614960843160971475293569891770875578539911593659510509023684605367960701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F01AtanShifted.lo) = N3.frac (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082F01AtanPositive.lo = N3.frac (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd3e7e53fa75803
  have hBridge46 : q11EdgeS002G037082F01AtanPositive.hi = N3.frac (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651a166f7112ce6a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F01AtanShifted.hi) = q11EdgeS002G037082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F01AtanShifted.lo) = q11EdgeS002G037082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082F01AtanValue_exact : atanI q11EdgeS002G037082F01AtanArgument = q11EdgeS002G037082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082F01AtanArgument q11EdgeS002G037082F01AtanMagnitude q11EdgeS002G037082F01AtanPositive q11EdgeS002G037082F01AtanValue
    q11EdgeS002G037082F01AtanMagnitude_exact q11EdgeS002G037082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01AtanArgument = N3.frac (19587112612372998351949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (19587112612372998351949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19587112612372998351949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F01AtanPositive.lo = N3.frac (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd3e7e53fa75803
  have hBridge10 : q11EdgeS002G037082F01AtanPositive.hi = N3.frac (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651a166f7112ce6a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1669080880033 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 797190656823360785309800370659451012648901404992331011342332385055872328499333416765190383230294432363635349243889726885480780282225612176864902508182124480112748749737951232 rfl
  have hInt13 : (4476637975291677062156953386594157778202937336453557049647590132806249346823518689010407628556148545740577626056895375053500893513120224255676739342924123286531399382220218057 : Int) * 1099511627776 < ((1669080880033 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2151806941830273425385082227212533063583071414287866057503164808461934608681637889729147642946112622813598464486629141086723046139962538424878767997086713919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G037082F01AtanPositive.lo) = N3.frac (1669080880033) 1099511627776 := root129_rdn_cert (1669080880033 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1669080880035 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 797203115085939240551325678943074699447360459047544224547856035134295898866273481387789331871269910671974006847368756144483285470111229743252561059662784185878453218101428223 rfl
  have hInt17 : (4476637975294359171179193763561702001706943347591374482869139032445242500211734331297828908327733920591795212725436102742000719819145582110427643284826167283871286863164530999 : Int) * 1099511627776 ≤ (1669080880035 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2151794483567694970143556918928909376784612360232652844297641158383511038314697825106548694305137144505259806883150111827720540952076920858491109445606054214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G037082F01AtanPositive.hi) = N3.frac (1669080880035) 1099511627776 := root129_rup_cert (1669080880035 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082F01AtanValue.lo = N3.frac (1669080880033) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G037082F01AtanValue.hi = N3.frac (1669080880035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669080880033 : Int) * 1099511627776 = (1669080880033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082F01AtanPositive.lo) = q11EdgeS002G037082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669080880035 : Int) * 1099511627776 = (1669080880035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082F01AtanPositive.hi) = q11EdgeS002G037082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082F01 : EV := ⟨⟨((1875071947681 : Rat) / 1099511627776), ((1875071947687 : Rat) / 1099511627776)⟩, ⟨((1493900229901 : Rat) / 1099511627776), ((746950114951 : Rat) / 549755813888)⟩, ⟨((1669080880033 : Rat) / 1099511627776), ((1669080880035 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G037082F01AtU_exact : edge q11EdgeS002G037082F01U q11EdgeS002G037082Y = q11EdgeS002G037082F01 := by
  refine q11Edge082_exact q11EdgeS002G037082F01U q11EdgeS002G037082Y q11EdgeS002G037082F01LogArgument q11EdgeS002G037082F01AtanArgument q11EdgeS002G037082F01LogValue q11EdgeS002G037082F01AtanValue q11EdgeS002G037082F01
    q11EdgeS002G037082F01LogArgument_exact q11EdgeS002G037082F01AtanArgument_exact q11EdgeS002G037082F01LogValue_exact q11EdgeS002G037082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F01U = N3.frac (19587112612372998351949) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (19587112612372998351949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19587112612372998351949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082F01LogValue.lo = N3.frac (1493900229901) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G037082F01LogValue.hi = N3.frac (746950114951) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1493900229901 : Int) * (1099511627776 : Int) = (1493900229901 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) = N3.frac (1493900229901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746950114951 : Int) * (549755813888 : Int) = (746950114951 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) = N3.frac (746950114951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082F01AtanValue.lo = N3.frac (1669080880033) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G037082F01AtanValue.hi = N3.frac (1669080880035) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1493900229901 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394388602125 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) - (1 : Rat)) = N3.frac (394388602125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44339611403179417015979910103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19587112612372998351949 : Int) * (394388602125 : Int) * (44339611403179417015979910103040 : Int) = (61799471702869950392960759034333 : Int) * 5040830206232774005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) - (1 : Rat))) = N3.frac (61799471702869950392960759034333) (44339611403179417015979910103040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (1669080880033 : Int) * (8660080352183479885933576192 : Int) = (2698414609180231759617734375 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.lo) = N3.frac (2698414609180231759617734375) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44339611403179417015979910103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44339611403179417015979910103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((61799471702869950392960759034333 : Int) * 8660080352183479885933576192 + (2698414609180231759617734375 : Int) * 44339611403179417015979910103040) * (44339611403179417015979910103040 : Int) = (75615354501872737002203559034333 : Int) * 44339611403179417015979910103040 * 8660080352183479885933576192 := rfl
  have hBridge57 : ((q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.lo)) = N3.frac (75615354501872737002203559034333) (44339611403179417015979910103040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746950114951 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197194301063 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) - (1 : Rat)) = N3.frac (197194301063) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19587112612372998351949 : Int) * (197194301063 : Int) * (2771225712698713563498744381440000 : Int) = (3862466981439165455866233938821787 : Int) * 5040830206232774005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) - (1 : Rat))) = N3.frac (3862466981439165455866233938821787) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (1669080880035 : Int) * (8660080352183479885933576192 : Int) = (2698414609183465173458203125 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.hi) = N3.frac (2698414609183465173458203125) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3862466981439165455866233938821787 : Int) * 8660080352183479885933576192 + (2698414609183465173458203125 : Int) * 2771225712698713563498744381440000) * (2771225712698713563498744381440000 : Int) = (4725959656377874311372858938821787 : Int) * 2771225712698713563498744381440000 * 8660080352183479885933576192 := rfl
  have hBridge77 : ((q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.hi)) = N3.frac (4725959656377874311372858938821787) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44339611403179417015979910103040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1875071947681 : Int) * 44339611403179417015979910103040 ≤ (75615354501872737002203559034333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35075881645618555065485301383168 rfl
  have hInt80 : (75615354501872737002203559034333 : Int) * 1099511627776 < ((1875071947681 : Int)+1) * 44339611403179417015979910103040 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9263729757560861950494608719871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.lo))) = N3.frac (1875071947681) 1099511627776 := root129_rdn_cert (1875071947681 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771225712698713563498744381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1875071947687 : Int)-1) * 2771225712698713563498744381440000 < (4725959656377874311372858938821787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241899432090937168624914595315711 rfl
  have hInt84 : (4725959656377874311372858938821787 : Int) * 1099511627776 ≤ (1875071947687 : Int) * 2771225712698713563498744381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2529326280607776394873829786124288 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.hi))) = N3.frac (1875071947687) 1099511627776 := root129_rup_cert (1875071947687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082F01.g.lo = N3.frac (1875071947681) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1875071947681 : Int) * 1099511627776 = (1875071947681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.lo))) = q11EdgeS002G037082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082F01.g.hi = N3.frac (1875071947687) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1875071947687 : Int) * 1099511627776 = (1875071947687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F01AtanValue.hi))) = q11EdgeS002G037082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082F01.l.lo = N3.frac (1493900229901) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1493900229901 : Int) * 1099511627776 = (1493900229901 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.lo) = q11EdgeS002G037082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082F01.l.hi = N3.frac (746950114951) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746950114951 : Int) * 549755813888 = (746950114951 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F01LogValue.hi) = q11EdgeS002G037082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082F01.a.lo = N3.frac (1669080880033) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669080880033 : Int) * 1099511627776 = (1669080880033 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G037082F01AtanValue.lo = q11EdgeS002G037082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082F01.a.hi = N3.frac (1669080880035) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669080880035 : Int) * 1099511627776 = (1669080880035 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G037082F01AtanValue.hi = q11EdgeS002G037082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082F01_exact : edge (q11EdgeS002G037082X + frequencyEdge 1) q11EdgeS002G037082Y = q11EdgeS002G037082F01 := by
  rw [q11EdgeS002G037082F01U_exact]
  exact q11EdgeS002G037082F01AtU_exact

end Li2Lean.P0.Q11Data
end
