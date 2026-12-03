/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082F04U : Rat := ((36389522227571708549 : Rat) / 5495913327066005000)
def q11EdgeS004G015082F04LogArgument : Rat := ((1339896361384611402469327344160999685401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082F04AtanArgument : Rat := ((36389522227571708549 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082F04U_exact : q11EdgeS004G015082X + frequencyEdge 4 = q11EdgeS004G015082F04U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 2 + (9 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (36389522227571708549 : Int) * 5495913327066005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G015082X + frequencyEdge 4) = N3.frac (36389522227571708549) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082F04U = N3.frac (36389522227571708549) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36389522227571708549 : Int) * 5495913327066005000 = (36389522227571708549 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X + frequencyEdge 4) = q11EdgeS004G015082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082F04LogArgument_exact : q11EdgeS004G015082F04U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082F04LogArgument := by
  have hBridge1 : q11EdgeS004G015082F04U = N3.frac (36389522227571708549) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36389522227571708549 : Int) * (36389522227571708549 : Int) * (30205063298621724447301626660025000000 : Int) = (1324197327950935441431729687910999685401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082F04U * q11EdgeS004G015082F04U) = N3.frac (1324197327950935441431729687910999685401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04U ^ 2) = (q11EdgeS004G015082F04U * q11EdgeS004G015082F04U) := pow_two q11EdgeS004G015082F04U
  have hBridge8 : (q11EdgeS004G015082F04U ^ 2) = N3.frac (1324197327950935441431729687910999685401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1324197327950935441431729687910999685401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (1339896361384611402469327344160999685401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082F04U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (1339896361384611402469327344160999685401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082F04LogArgument = N3.frac (1339896361384611402469327344160999685401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339896361384611402469327344160999685401 : Int) * 30205063298621724447301626660025000000 = (1339896361384611402469327344160999685401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082F04U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082F04AtanArgument_exact : q11EdgeS004G015082F04U / q11EdgeS004G015082Y = q11EdgeS004G015082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G015082F04U = N3.frac (36389522227571708549) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36389522227571708549 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (36389522227571708549 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082F04U / q11EdgeS004G015082Y) = N3.frac (36389522227571708549) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082F04AtanArgument = N3.frac (36389522227571708549) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36389522227571708549 : Int) * 3962200579687500000 = (36389522227571708549 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082F04U / q11EdgeS004G015082Y) = q11EdgeS004G015082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082F04LogK : Int := 6
def q11EdgeS004G015082F04LogDown : Rat := ((762098856775 : Rat) / 1099511627776)
def q11EdgeS004G015082F04LogUp : Rat := ((95262357097 : Rat) / 137438953472)
def q11EdgeS004G015082F04LogY : Rat := ((-337412771001 : Rat) / 1861610484551)
theorem q11EdgeS004G015082F04LogK_exact : logRed q11EdgeS004G015082F04LogArgument = q11EdgeS004G015082F04LogK := by
  have hBridge1 : q11EdgeS004G015082F04LogArgument = N3.frac (1339896361384611402469327344160999685401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11020146019901189159780486197790525399 : Int) * 1339896361384611402469327344160999685401 + (488853587493275860785379335364476661500 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082F04LogArgument.num = (1339896361384611402469327344160999685401 : Int) ∧ q11EdgeS004G015082F04LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-11020146019901189159780486197790525399) (488853587493275860785379335364476661500) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1339896361384611402469327344160999685401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1339896361384611402469327344160999685401 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1339896361384611402469327344160999685401 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (966562025555895182313652053120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1339896361384611402469327344160999685401 : Int) * 1 * (966562025555895182313652053120800000000 : Int) = (1339896361384611402469327344160999685401 : Int) * 30205063298621724447301626660025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082F04LogArgument / pow2z (5 : Int)) = N3.frac (1339896361384611402469327344160999685401) (966562025555895182313652053120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (966562025555895182313652053120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966562025555895182313652053120799999999 rfl
  have hInt41 : (4 : Int) * 966562025555895182313652053120800000000 < (1339896361384611402469327344160999685401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153440981930253478153373819999799056202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G015082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 124 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G015082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1339896361384611402469327344160999685401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G015082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G015082F04LogDown_exact : rdn (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK) = q11EdgeS004G015082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogArgument = N3.frac (1339896361384611402469327344160999685401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1933124051111790364627304106241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1339896361384611402469327344160999685401 : Int) * 1 * (1933124051111790364627304106241600000000 : Int) = (1339896361384611402469327344160999685401 : Int) * 30205063298621724447301626660025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK) = N3.frac (1339896361384611402469327344160999685401) (1933124051111790364627304106241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1933124051111790364627304106241600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (762098856775 : Int) * 1933124051111790364627304106241600000000 ≤ (1339896361384611402469327344160999685401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581527720331515773261231163837413298176 rfl
  have hInt18 : (1339896361384611402469327344160999685401 : Int) * 1099511627776 < ((762098856775 : Int)+1) * 1933124051111790364627304106241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1351596330780274591366072942404186701823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK)) = N3.frac (762098856775) 1099511627776 := root129_rdn_cert (762098856775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F04LogDown = N3.frac (762098856775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (762098856775 : Int) * 1099511627776 = (762098856775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK)) = q11EdgeS004G015082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F04LogUp_exact : rup (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK) = q11EdgeS004G015082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogArgument = N3.frac (1339896361384611402469327344160999685401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1933124051111790364627304106241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1339896361384611402469327344160999685401 : Int) * 1 * (1933124051111790364627304106241600000000 : Int) = (1339896361384611402469327344160999685401 : Int) * 30205063298621724447301626660025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK) = N3.frac (1339896361384611402469327344160999685401) (1933124051111790364627304106241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1933124051111790364627304106241600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((762098856776 : Int)-1) * 1933124051111790364627304106241600000000 < (1339896361384611402469327344160999685401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581527720331515773261231163837413298175 rfl
  have hInt18 : (1339896361384611402469327344160999685401 : Int) * 1099511627776 ≤ (762098856776 : Int) * 1933124051111790364627304106241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1351596330780274591366072942404186701824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK)) = N3.frac (762098856776) 1099511627776 := root129_rup_cert (762098856776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F04LogUp = N3.frac (95262357097) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (762098856776 : Int) * 137438953472 = (95262357097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082F04LogArgument / pow2z q11EdgeS004G015082F04LogK)) = q11EdgeS004G015082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F04LogY_exact : logCoordinate q11EdgeS004G015082F04LogDown = q11EdgeS004G015082F04LogY := by
  have hBridge1 : q11EdgeS004G015082F04LogDown = N3.frac (762098856775) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((762098856775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-337412771001 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082F04LogDown - (1 : Rat)) = N3.frac (-337412771001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((762098856775 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1861610484551 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082F04LogDown + (1 : Rat)) = N3.frac (1861610484551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-337412771001 : Int) * 1099511627776 * (1861610484551 : Int) = (-337412771001 : Int) * 1099511627776 * (1861610484551 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082F04LogDown - (1 : Rat)) / (q11EdgeS004G015082F04LogDown + (1 : Rat))) = N3.frac (-337412771001) (1861610484551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082F04LogDown = ((q11EdgeS004G015082F04LogDown - (1 : Rat)) / (q11EdgeS004G015082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082F04LogDown = N3.frac (-337412771001) (1861610484551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt23 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-337412771001 : Int) * 1861610484551 = (-337412771001 : Int) * 1861610484551 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082F04LogDown = q11EdgeS004G015082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082F04LogH0 : Rat := ((194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212 : Rat) / 192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385)
def q11EdgeS004G015082F04LogH1 : Rat := ((56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481 : Rat) / 166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155)
def q11EdgeS004G015082F04LogH2 : Rat := ((3282144606292466954083066338770125954317585810886333477184472865089336552032 : Rat) / 16024837226941118296361111732412114632505128689322567299663442989961907498385)
def q11EdgeS004G015082F04LogH3 : Rat := ((135580040992786097077701542182555579581402273728471 : Rat) / 924796100994503081010973802241487526612355674546477)
def q11EdgeS004G015082F04LogH4 : Rat := ((39146155960403458505265620 : Rat) / 343093766022830691957488499)
def q11EdgeS004G015082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F04LogP1 : Rat := ((113847378034573266542001 : Rat) / 3465593596190209009671601)
def q11EdgeS004G015082F04LogP2 : Rat := ((12961225485347035490599192206140245784297084001 : Rat) / 12010338973954585467674984444694643202757865903201)
def q11EdgeS004G015082F04LogP3 : Rat := ((1475601537621649314093541016198607437286042912285700441525721091626001 : Rat) / 41622953836210696873665225278992505538974360232006668310814137636264694801)
def q11EdgeS004G015082F04LogP4 : Rat := ((167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001 : Rat) / 144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401)
def q11EdgeS004G015082F04LogP5 : Rat := ((19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001 : Rat) / 499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001)
def q11EdgeS004G015082F04LogP6 : Rat := ((2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001 : Rat) / 1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601)
theorem q11EdgeS004G015082F04LogH6_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 6 0 = q11EdgeS004G015082F04LogH6 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082F04LogH5_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 5 1 = q11EdgeS004G015082F04LogH5 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113847378034573266542001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3465593596190209009671601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH6)) = q11EdgeS004G015082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 5 0 q11EdgeS004G015082F04LogH6 q11EdgeS004G015082F04LogH5 q11EdgeS004G015082F04LogH6_exact hBridge32
theorem q11EdgeS004G015082F04LogH4_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 4 2 = q11EdgeS004G015082F04LogH4 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH4 = N3.frac (39146155960403458505265620) (343093766022830691957488499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38121529558092299106387611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113847378034573266542001 : Int) * (1 : Int) * (38121529558092299106387611 : Int) = (113847378034573266542001 : Int) * 3465593596190209009671601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH5) = N3.frac (113847378034573266542001) (38121529558092299106387611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38121529558092299106387611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343093766022830691957488499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38121529558092299106387611 + (113847378034573266542001 : Int) * 9) * (343093766022830691957488499 : Int) = (39146155960403458505265620 : Int) * 9 * 38121529558092299106387611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH5)) = N3.frac (39146155960403458505265620) (343093766022830691957488499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343093766022830691957488499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343093766022830691957488499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39146155960403458505265620 : Int) * 343093766022830691957488499 = (39146155960403458505265620 : Int) * 343093766022830691957488499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH5)) = q11EdgeS004G015082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 4 1 q11EdgeS004G015082F04LogH5 q11EdgeS004G015082F04LogH4 q11EdgeS004G015082F04LogH5_exact hBridge32
theorem q11EdgeS004G015082F04LogH3_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 3 3 = q11EdgeS004G015082F04LogH3 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH3 = N3.frac (135580040992786097077701542182555579581402273728471) (924796100994503081010973802241487526612355674546477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F04LogH4 = N3.frac (39146155960403458505265620) (343093766022830691957488499) := rfl
  have hInt19 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343093766022830691957488499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132113728713500440144424828891641075230336524935211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113847378034573266542001 : Int) * (39146155960403458505265620 : Int) * (132113728713500440144424828891641075230336524935211 : Int) = (495187468469379561896673327273500621580821256180 : Int) * 3465593596190209009671601 * 343093766022830691957488499 := rfl
  have hBridge23 : ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH4) = N3.frac (495187468469379561896673327273500621580821256180) (132113728713500440144424828891641075230336524935211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132113728713500440144424828891641075230336524935211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (924796100994503081010973802241487526612355674546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132113728713500440144424828891641075230336524935211 + (495187468469379561896673327273500621580821256180 : Int) * 7) * (924796100994503081010973802241487526612355674546477 : Int) = (135580040992786097077701542182555579581402273728471 : Int) * 7 * 132113728713500440144424828891641075230336524935211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH4)) = N3.frac (135580040992786097077701542182555579581402273728471) (924796100994503081010973802241487526612355674546477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (924796100994503081010973802241487526612355674546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (924796100994503081010973802241487526612355674546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135580040992786097077701542182555579581402273728471 : Int) * 924796100994503081010973802241487526612355674546477 = (135580040992786097077701542182555579581402273728471 : Int) * 924796100994503081010973802241487526612355674546477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH4)) = q11EdgeS004G015082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 3 2 q11EdgeS004G015082F04LogH4 q11EdgeS004G015082F04LogH3 q11EdgeS004G015082F04LogH4_exact hBridge32
theorem q11EdgeS004G015082F04LogH2_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 2 4 = q11EdgeS004G015082F04LogH2 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH2 = N3.frac (3282144606292466954083066338770125954317585810886333477184472865089336552032) (16024837226941118296361111732412114632505128689322567299663442989961907498385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F04LogH3 = N3.frac (135580040992786097077701542182555579581402273728471) (924796100994503081010973802241487526612355674546477) := rfl
  have hInt19 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (924796100994503081010973802241487526612355674546477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3204967445388223659272222346482422926501025737864513459932688597992381499677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113847378034573266542001 : Int) * (135580040992786097077701542182555579581402273728471 : Int) * (3204967445388223659272222346482422926501025737864513459932688597992381499677 : Int) = (15435432180848658962168798457540605563312014604364003450356853419391010471 : Int) * 3465593596190209009671601 * 924796100994503081010973802241487526612355674546477 := rfl
  have hBridge23 : ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH3) = N3.frac (15435432180848658962168798457540605563312014604364003450356853419391010471) (3204967445388223659272222346482422926501025737864513459932688597992381499677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3204967445388223659272222346482422926501025737864513459932688597992381499677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16024837226941118296361111732412114632505128689322567299663442989961907498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3204967445388223659272222346482422926501025737864513459932688597992381499677 + (15435432180848658962168798457540605563312014604364003450356853419391010471 : Int) * 5) * (16024837226941118296361111732412114632505128689322567299663442989961907498385 : Int) = (3282144606292466954083066338770125954317585810886333477184472865089336552032 : Int) * 5 * 3204967445388223659272222346482422926501025737864513459932688597992381499677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH3)) = N3.frac (3282144606292466954083066338770125954317585810886333477184472865089336552032) (16024837226941118296361111732412114632505128689322567299663442989961907498385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16024837226941118296361111732412114632505128689322567299663442989961907498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16024837226941118296361111732412114632505128689322567299663442989961907498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3282144606292466954083066338770125954317585810886333477184472865089336552032 : Int) * 16024837226941118296361111732412114632505128689322567299663442989961907498385 = (3282144606292466954083066338770125954317585810886333477184472865089336552032 : Int) * 16024837226941118296361111732412114632505128689322567299663442989961907498385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH3)) = q11EdgeS004G015082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 2 3 q11EdgeS004G015082F04LogH3 q11EdgeS004G015082F04LogH2 q11EdgeS004G015082F04LogH3_exact hBridge32
theorem q11EdgeS004G015082F04LogH1_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 1 5 = q11EdgeS004G015082F04LogH1 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH1 = N3.frac (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481) (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F04LogH2 = N3.frac (3282144606292466954083066338770125954317585810886333477184472865089336552032) (16024837226941118296361111732412114632505128689322567299663442989961907498385) := rfl
  have hInt19 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16024837226941118296361111732412114632505128689322567299663442989961907498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55535573273677606656032573842241387460942467927315071126711232321605593956017355690978886988287864385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113847378034573266542001 : Int) * (3282144606292466954083066338770125954317585810886333477184472865089336552032 : Int) * (55535573273677606656032573842241387460942467927315071126711232321605593956017355690978886988287864385 : Int) = (373663557756714124176743889423885604834726640011285702494759788160176044610380995824210677049896032 : Int) * 3465593596190209009671601 * 16024837226941118296361111732412114632505128689322567299663442989961907498385 := rfl
  have hBridge23 : ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH2) = N3.frac (373663557756714124176743889423885604834726640011285702494759788160176044610380995824210677049896032) (55535573273677606656032573842241387460942467927315071126711232321605593956017355690978886988287864385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55535573273677606656032573842241387460942467927315071126711232321605593956017355690978886988287864385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55535573273677606656032573842241387460942467927315071126711232321605593956017355690978886988287864385 + (373663557756714124176743889423885604834726640011285702494759788160176044610380995824210677049896032 : Int) * 3) * (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 : Int) = (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481 : Int) * 3 * 55535573273677606656032573842241387460942467927315071126711232321605593956017355690978886988287864385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH2)) = N3.frac (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481) (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481 : Int) * 166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 = (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481 : Int) * 166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH2)) = q11EdgeS004G015082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 1 4 q11EdgeS004G015082F04LogH2 q11EdgeS004G015082F04LogH1 q11EdgeS004G015082F04LogH2_exact hBridge32
theorem q11EdgeS004G015082F04LogH0_exact : hsum (q11EdgeS004G015082F04LogY ^ 2) 0 6 = q11EdgeS004G015082F04LogH0 := by
  have hBridge1 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt2 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge6 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge8 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F04LogH0 = N3.frac (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212) (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F04LogH1 = N3.frac (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481) (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155) := rfl
  have hInt19 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113847378034573266542001 : Int) * (56656563946947749028562805510513044275446647847348928234195511686086122089848498678451519019437552481 : Int) * (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) = (2150067084602711605531890415590410639802937687339464821914803138465327418502832506356447614603608450693906750122915276084827 : Int) * 3465593596190209009671601 * 166606719821032819968097721526724162382827403781945213380133696964816781868052067072936660964863593155 := rfl
  have hBridge23 : ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH1) = N3.frac (2150067084602711605531890415590410639802937687339464821914803138465327418502832506356447614603608450693906750122915276084827) (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 + (2150067084602711605531890415590410639802937687339464821914803138465327418502832506356447614603608450693906750122915276084827 : Int) * 1) * (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) = (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212 : Int) * 1 * 192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH1)) = N3.frac (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212) (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212 : Int) * 192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 = (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212 : Int) * 192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F04LogY ^ 2) * q11EdgeS004G015082F04LogH1)) = q11EdgeS004G015082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 0 5 q11EdgeS004G015082F04LogH1 q11EdgeS004G015082F04LogH0 q11EdgeS004G015082F04LogH1_exact hBridge32
theorem q11EdgeS004G015082F04LogP0_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F04LogP0 := by
  have hBridge1 : q11EdgeS004G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082F04LogP1_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F04LogP1 := by
  have hBridge1 : q11EdgeS004G015082F04LogP1 = N3.frac (113847378034573266542001) (3465593596190209009671601) := rfl
  have hBridge2 : q11EdgeS004G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt4 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge8 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge10 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (113847378034573266542001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1 * 3465593596190209009671601 := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogP0 * (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113847378034573266542001 : Int) * 3465593596190209009671601 = (113847378034573266542001 : Int) * 3465593596190209009671601 := rfl
  have hBridge19 : (q11EdgeS004G015082F04LogP0 * (q11EdgeS004G015082F04LogY ^ 2)) = q11EdgeS004G015082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 0 q11EdgeS004G015082F04LogP0 q11EdgeS004G015082F04LogP1 q11EdgeS004G015082F04LogP0_exact hBridge19
theorem q11EdgeS004G015082F04LogP2_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F04LogP2 := by
  have hBridge1 : q11EdgeS004G015082F04LogP2 = N3.frac (12961225485347035490599192206140245784297084001) (12010338973954585467674984444694643202757865903201) := rfl
  have hBridge2 : q11EdgeS004G015082F04LogP1 = N3.frac (113847378034573266542001) (3465593596190209009671601) := rfl
  have hBridge3 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt4 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge8 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge10 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge9.trans hBridge8
  have hInt11 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12010338973954585467674984444694643202757865903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113847378034573266542001 : Int) * (113847378034573266542001 : Int) * (12010338973954585467674984444694643202757865903201 : Int) = (12961225485347035490599192206140245784297084001 : Int) * 3465593596190209009671601 * 3465593596190209009671601 := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogP1 * (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (12961225485347035490599192206140245784297084001) (12010338973954585467674984444694643202757865903201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12010338973954585467674984444694643202757865903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12010338973954585467674984444694643202757865903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12961225485347035490599192206140245784297084001 : Int) * 12010338973954585467674984444694643202757865903201 = (12961225485347035490599192206140245784297084001 : Int) * 12010338973954585467674984444694643202757865903201 := rfl
  have hBridge19 : (q11EdgeS004G015082F04LogP1 * (q11EdgeS004G015082F04LogY ^ 2)) = q11EdgeS004G015082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 1 q11EdgeS004G015082F04LogP1 q11EdgeS004G015082F04LogP2 q11EdgeS004G015082F04LogP1_exact hBridge19
theorem q11EdgeS004G015082F04LogP3_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F04LogP3 := by
  have hBridge1 : q11EdgeS004G015082F04LogP3 = N3.frac (1475601537621649314093541016198607437286042912285700441525721091626001) (41622953836210696873665225278992505538974360232006668310814137636264694801) := rfl
  have hBridge2 : q11EdgeS004G015082F04LogP2 = N3.frac (12961225485347035490599192206140245784297084001) (12010338973954585467674984444694643202757865903201) := rfl
  have hBridge3 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt4 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge8 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge10 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge9.trans hBridge8
  have hInt11 : (12010338973954585467674984444694643202757865903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41622953836210696873665225278992505538974360232006668310814137636264694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12961225485347035490599192206140245784297084001 : Int) * (113847378034573266542001 : Int) * (41622953836210696873665225278992505538974360232006668310814137636264694801 : Int) = (1475601537621649314093541016198607437286042912285700441525721091626001 : Int) * 12010338973954585467674984444694643202757865903201 * 3465593596190209009671601 := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogP2 * (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (1475601537621649314093541016198607437286042912285700441525721091626001) (41622953836210696873665225278992505538974360232006668310814137636264694801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41622953836210696873665225278992505538974360232006668310814137636264694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41622953836210696873665225278992505538974360232006668310814137636264694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1475601537621649314093541016198607437286042912285700441525721091626001 : Int) * 41622953836210696873665225278992505538974360232006668310814137636264694801 = (1475601537621649314093541016198607437286042912285700441525721091626001 : Int) * 41622953836210696873665225278992505538974360232006668310814137636264694801 := rfl
  have hBridge19 : (q11EdgeS004G015082F04LogP2 * (q11EdgeS004G015082F04LogY ^ 2)) = q11EdgeS004G015082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 2 q11EdgeS004G015082F04LogP2 q11EdgeS004G015082F04LogP3 q11EdgeS004G015082F04LogP2_exact hBridge19
theorem q11EdgeS004G015082F04LogP4_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F04LogP4 := by
  have hBridge1 : q11EdgeS004G015082F04LogP4 = N3.frac (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001) (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401) := rfl
  have hBridge2 : q11EdgeS004G015082F04LogP3 = N3.frac (1475601537621649314093541016198607437286042912285700441525721091626001) (41622953836210696873665225278992505538974360232006668310814137636264694801) := rfl
  have hBridge3 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt4 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge8 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge10 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge9.trans hBridge8
  have hInt11 : (41622953836210696873665225278992505538974360232006668310814137636264694801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1475601537621649314093541016198607437286042912285700441525721091626001 : Int) * (113847378034573266542001 : Int) * (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 : Int) = (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001 : Int) * 41622953836210696873665225278992505538974360232006668310814137636264694801 * 3465593596190209009671601 := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogP3 * (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001) (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001 : Int) * 144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 = (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001 : Int) * 144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 := rfl
  have hBridge19 : (q11EdgeS004G015082F04LogP3 * (q11EdgeS004G015082F04LogY ^ 2)) = q11EdgeS004G015082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 3 q11EdgeS004G015082F04LogP3 q11EdgeS004G015082F04LogP4 q11EdgeS004G015082F04LogP3_exact hBridge19
theorem q11EdgeS004G015082F04LogP5_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F04LogP5 := by
  have hBridge1 : q11EdgeS004G015082F04LogP5 = N3.frac (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001) (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001) := rfl
  have hBridge2 : q11EdgeS004G015082F04LogP4 = N3.frac (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001) (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401) := rfl
  have hBridge3 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt4 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge8 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge10 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge9.trans hBridge8
  have hInt11 : (144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167993366082009495715027889517012076309273509638741091471486399703866096625356462471650168001 : Int) * (113847378034573266542001 : Int) * (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 : Int) = (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001 : Int) * 144248242269292484820863828161665941456993423187831353575873330705469075210434690106438667502046401 * 3465593596190209009671601 := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogP4 * (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001) (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001 : Int) * 499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 = (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001 : Int) * 499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 := rfl
  have hBridge19 : (q11EdgeS004G015082F04LogP4 * (q11EdgeS004G015082F04LogY ^ 2)) = q11EdgeS004G015082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 4 q11EdgeS004G015082F04LogP4 q11EdgeS004G015082F04LogP5 q11EdgeS004G015082F04LogP4_exact hBridge19
theorem q11EdgeS004G015082F04LogP6_exact : (q11EdgeS004G015082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F04LogP6 := by
  have hBridge1 : q11EdgeS004G015082F04LogP6 = N3.frac (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001) (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601) := rfl
  have hBridge2 : q11EdgeS004G015082F04LogP5 = N3.frac (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001) (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001) := rfl
  have hBridge3 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hInt4 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge8 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge10 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge9.trans hBridge8
  have hInt11 : (499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19125604255638993481099424938082259390877807342791274172083199527226472594872665480658050519064558111340123972710001 : Int) * (113847378034573266542001 : Int) * (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 : Int) = (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001 : Int) * 499905784670153858155024188490337092781421055184655987173091577629229986661251462860165389706636275975467062939268473958001 * 3465593596190209009671601 := rfl
  have hBridge15 : (q11EdgeS004G015082F04LogP5 * (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001) (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001 : Int) * 1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 = (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001 : Int) * 1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 := rfl
  have hBridge19 : (q11EdgeS004G015082F04LogP5 * (q11EdgeS004G015082F04LogY ^ 2)) = q11EdgeS004G015082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04LogY ^ 2) 5 q11EdgeS004G015082F04LogP5 q11EdgeS004G015082F04LogP6 q11EdgeS004G015082F04LogP5_exact hBridge19
def q11EdgeS004G015082F04LogPositive : QI := ⟨((4169719703317 : Rat) / 1099511627776), ((1042429926089 : Rat) / 274877906944)⟩
theorem q11EdgeS004G015082F04LogPositive_exact : logPos q11EdgeS004G015082F04LogArgument q11EdgeS004G015082F04LogK = q11EdgeS004G015082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082F04LogArgument q11EdgeS004G015082F04LogK q11EdgeS004G015082F04LogDown q11EdgeS004G015082F04LogUp q11EdgeS004G015082F04LogY q11EdgeS004G015082F04LogH0 q11EdgeS004G015082F04LogP6 q11EdgeS004G015082F04LogPositive
    q11EdgeS004G015082F04LogDown_exact q11EdgeS004G015082F04LogUp_exact q11EdgeS004G015082F04LogY_exact q11EdgeS004G015082F04LogH0_exact q11EdgeS004G015082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04LogDown = N3.frac (762098856775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082F04LogUp = N3.frac (95262357097) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G015082F04LogY = N3.frac (-337412771001) (1861610484551) := rfl
  have hBridge7 : q11EdgeS004G015082F04LogH0 = N3.frac (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212) (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385) := rfl
  have hBridge8 : q11EdgeS004G015082F04LogP6 = N3.frac (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001) (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (762098856775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762098856774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1861610484551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1861610484550 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-337412771001 : Int) * 1 < (0 : Int) * 1861610484551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337412771000 rfl
  have hBridge16 : q11EdgeS004G015082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082F04LogY) = N3.frac (337412771001) (1861610484551) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-337412771001) (1861610484551))
  have hInt18 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-337412771001 : Int) * (194613794182611946995216202984370191360650043933432019883555060525718872283084645707520122651658574701248725981741277749915212 : Int) * (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) = (-65665179570173390847543634740050032159781561876211687412970842322939076524556405608010704767863507558510488368420268656661277973722367212 : Int) * 1861610484551 * 192463727098009235389684312568779780720847106246092555061640257387253544864581813201163675037054966250554819231618362473830385 := rfl
  have hBridge22 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0) = N3.frac (-65665179570173390847543634740050032159781561876211687412970842322939076524556405608010704767863507558510488368420268656661277973722367212) (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65665179570173390847543634740050032159781561876211687412970842322939076524556405608010704767863507558510488368420268656661277973722367212 : Int) * (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) = (-131330359140346781695087269480100064319563123752423374825941684645878153049112811216021409535727015117020976736840537313322555947444734424 : Int) * 1 * 358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) = N3.frac (-131330359140346781695087269480100064319563123752423374825941684645878153049112811216021409535727015117020976736840537313322555947444734424) (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3225184848686219999893534418318115444656555084512557343260935265043656303024205530736115770734040670333231971630667112246960246396024769932448749232441249594151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337412771001 : Int) * (2177399897831375736089297640263384076548036384033272844645031426056149141044250515064547038872427152523906258627306451713316138766059252001 : Int) * (3225184848686219999893534418318115444656555084512557343260935265043656303024205530736115770734040670333231971630667112246960246396024769932448749232441249594151 : Int) = (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * 1861610484551 * 1732470286051326767387958784984662857179099261135700420977627204362576910272936372857109365790278504782415329100368488208759577115165324209676429601 := rfl
  have hBridge32 : ((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) = N3.frac (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001) (3225184848686219999893534418318115444656555084512557343260935265043656303024205530736115770734040670333231971630667112246960246396024769932448749232441249594151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1861610484551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-337412771001 : Int) * (-337412771001 : Int) * (3465593596190209009671601 : Int) = (113847378034573266542001 : Int) * 1861610484551 * 1861610484551 := rfl
  have hBridge37 : (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) = N3.frac (113847378034573266542001) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082F04LogY ^ 2) = (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogY) := pow_two q11EdgeS004G015082F04LogY
  have hBridge39 : (q11EdgeS004G015082F04LogY ^ 2) = N3.frac (113847378034573266542001) (3465593596190209009671601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3465593596190209009671601 - (113847378034573266542001 : Int) * 1) * (3465593596190209009671601 : Int) = (3351746218155635743129600 : Int) * 1 * 3465593596190209009671601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2)) = N3.frac (3351746218155635743129600) (3465593596190209009671601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3225184848686219999893534418318115444656555084512557343260935265043656303024205530736115770734040670333231971630667112246960246396024769932448749232441249594151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3465593596190209009671601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3119235080339635870694401481577640699950948910427810915258609519958063893849036582068366653672642475458276178957657613542610753739513744873492306508161587609600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3351746218155635743129600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * 3465593596190209009671601 * (3119235080339635870694401481577640699950948910427810915258609519958063893849036582068366653672642475458276178957657613542610753739513744873492306508161587609600 : Int) = (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * 3225184848686219999893534418318115444656555084512557343260935265043656303024205530736115770734040670333231971630667112246960246396024769932448749232441249594151 * (3351746218155635743129600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))) = N3.frac (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001) (3119235080339635870694401481577640699950948910427810915258609519958063893849036582068366653672642475458276178957657613542610753739513744873492306508161587609600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3119235080339635870694401481577640699950948910427810915258609519958063893849036582068366653672642475458276178957657613542610753739513744873492306508161587609600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * (1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 : Int) = (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * 1 * 3119235080339635870694401481577640699950948910427810915258609519958063893849036582068366653672642475458276178957657613542610753739513744873492306508161587609600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2)))) = N3.frac (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001) (1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G015082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G015082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((95262357097 : Int) * 1099511627776 - (762098856775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G015082F04LogUp - q11EdgeS004G015082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (762098856775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (762098856775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (762098856775 : Int) = (1 : Int) * 1099511627776 * (762098856775 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082F04LogUp - q11EdgeS004G015082F04LogDown) / q11EdgeS004G015082F04LogDown) = N3.frac (1) (762098856775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-131330359140346781695087269480100064319563123752423374825941684645878153049112811216021409535727015117020976736840537313322555947444734424 : Int) * 1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 - (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * 358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135) * (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) = (-44018603514338430528579117072172708329317389513291656981103797361325746293625958813122117968429714399535869913516579187676521393930816067148085648839604291106117 : Int) * 358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 * 1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) = N3.frac (-44018603514338430528579117072172708329317389513291656981103797361325746293625958813122117968429714399535869913516579187676521393930816067148085648839604291106117) (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44018603514338430528579117072172708329317389513291656981103797361325746293625958813122117968429714399535869913516579187676521393930816067148085648839604291106117 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600) * (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 : Int) = (8686522594805795195703513467284771077777901178631543775174321198658837909766742415513414744956192067105592131278959415071974803715911600923550778100828404773113026230867753359 : Int) * 120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogK : Rat) * L2.lo)) = N3.frac (8686522594805795195703513467284771077777901178631543775174321198658837909766742415513414744956192067105592131278959415071974803715911600923550778100828404773113026230867753359) (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-131330359140346781695087269480100064319563123752423374825941684645878153049112811216021409535727015117020976736840537313322555947444734424 : Int) * 1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 + (734682533104578777753885995981118888745612455022034783094765837692331914695066549047150310760854908067603281620206032397395002431789889106610764023001 : Int) * 358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135) * (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) = (-44018603401197320430473985298074264948225080646467338907710440764731807289006843950081869415168566542364214071105673818164792404731985692652442726421546631563963 : Int) * 358292492261416401761263230428089467102547709525974540078693767227533428906446566951400477522791798601716308702361273264816538076836882135 * 1559617540169817935347200740788820349975474455213905457629304759979031946924518291034183326836321237729138089478828806771305376869756872436746153254080793804800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) = N3.frac (-44018603401197320430473985298074264948225080646467338907710440764731807289006843950081869415168566542364214071105673818164792404731985692652442726421546631563963) (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (762098856775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44018603401197320430473985298074264948225080646467338907710440764731807289006843950081869415168566542364214071105673818164792404731985692652442726421546631563963 : Int) * 762098856775 + (1 : Int) * 120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600) * (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) = (-44018603401039741725919477365586316417093078717152265853943398889565944274950775580888916680589086020394634666857467474449312661587096739976095524486552029891259 : Int) * 120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 * 762098856775 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogUp - q11EdgeS004G015082F04LogDown) / q11EdgeS004G015082F04LogDown)) = N3.frac (-44018603401039741725919477365586316417093078717152265853943398889565944274950775580888916680589086020394634666857467474449312661587096739976095524486552029891259) (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44018603401039741725919477365586316417093078717152265853943398889565944274950775580888916680589086020394634666857467474449312661587096739976095524486552029891259 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600) * (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 : Int) = (8686522596966796187589274404215329240435728890469003837751551035505544802545137534824623737863139314221662457963100423926994764685511100357074589602653354729637583779455272561 : Int) * 120090550593075981021734457040739166948111533051470720237456466518385459913187908409632116166396735305143632889869818121390514018971279177629453800564221122969600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogUp - q11EdgeS004G015082F04LogDown) / q11EdgeS004G015082F04LogDown)) + ((q11EdgeS004G015082F04LogK : Rat) * L2.hi)) = N3.frac (8686522596966796187589274404215329240435728890469003837751551035505544802545137534824623737863139314221662457963100423926994764685511100357074589602653354729637583779455272561) (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4169719703317 : Int) * 2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 ≤ (8686522594805795195703513467284771077777901178631543775174321198658837909766742415513414744956192067105592131278959415071974803715911600923550778100828404773113026230867753359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2051156952221633683088672351083741814557662405413350561221696260462146282928109766642672253710601091890490434864906577824872216454652136959935367959296965930789472742181699584 rfl
  have hInt115 : (8686522594805795195703513467284771077777901178631543775174321198658837909766742415513414744956192067105592131278959415071974803715911600923550778100828404773113026230867753359 : Int) * 1099511627776 < ((4169719703317 : Int)+1) * 2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239388522652404651218701783757016832371344801531510283151176407201150605674870053792510626050078826496801147049419481924550124300262703311622512453076026069210527257818300415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogK : Rat) * L2.lo))) = N3.frac (4169719703317) 1099511627776 := root129_rdn_cert (4169719703317 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4169719704356 : Int)-1) * 2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 < (8686522596966796187589274404215329240435728890469003837751551035505544802545137534824623737863139314221662457963100423926994764685511100357074589602653354729637583779455272561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510672246833418272947198886528192252815358934328593726377465889892292791796187868570048837677452306853797658292283832580815385801603823110197421224187971896440920130858254335 rfl
  have hInt119 : (8686522596966796187589274404215329240435728890469003837751551035505544802545137534824623737863139314221662457963100423926994764685511100357074589602653354729637583779455272561 : Int) * 1099511627776 ≤ (4169719704356 : Int) * 2290545474874038334307374134840758646929007206944860844372872667663296888602979820435182879760679918387291581914326059749422340754914840271557880412372992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1779873228040620061360175248312566394113648272616267117995406777771004096806791951865134042083227611533493923622042227168606954953311017161360459188185020103559079869141745664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogUp - q11EdgeS004G015082F04LogDown) / q11EdgeS004G015082F04LogDown)) + ((q11EdgeS004G015082F04LogK : Rat) * L2.hi))) = N3.frac (4169719704356) 1099511627776 := root129_rup_cert (4169719704356 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082F04LogPositive.lo = N3.frac (4169719703317) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G015082F04LogPositive.hi = N3.frac (1042429926089) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4169719703317 : Int) * 1099511627776 = (4169719703317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogK : Rat) * L2.lo))) = q11EdgeS004G015082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4169719704356 : Int) * 274877906944 = (1042429926089 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082F04LogY * q11EdgeS004G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F04LogY) * q11EdgeS004G015082F04LogP6) / ((1 : Rat) - (q11EdgeS004G015082F04LogY ^ 2))))) + ((q11EdgeS004G015082F04LogUp - q11EdgeS004G015082F04LogDown) / q11EdgeS004G015082F04LogDown)) + ((q11EdgeS004G015082F04LogK : Rat) * L2.hi))) = q11EdgeS004G015082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082F04LogValue : QI := ⟨((4169719703317 : Rat) / 1099511627776), ((1042429926089 : Rat) / 274877906944)⟩
theorem q11EdgeS004G015082F04LogValue_exact : logI q11EdgeS004G015082F04LogArgument = q11EdgeS004G015082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082F04LogArgument q11EdgeS004G015082F04LogK q11EdgeS004G015082F04LogPositive q11EdgeS004G015082F04LogValue q11EdgeS004G015082F04LogK_exact q11EdgeS004G015082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04LogArgument = N3.frac (1339896361384611402469327344160999685401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (1339896361384611402469327344160999685401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1339896361384611402469327344160999685400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F04LogPositive.lo = N3.frac (4169719703317) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082F04LogPositive.hi = N3.frac (1042429926089) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G015082F04LogValue.lo = N3.frac (4169719703317) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082F04LogValue.hi = N3.frac (1042429926089) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4169719703317 : Int) * 1099511627776 = (4169719703317 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082F04LogPositive.lo = q11EdgeS004G015082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1042429926089 : Int) * 274877906944 = (1042429926089 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G015082F04LogPositive.hi = q11EdgeS004G015082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082F04AtanMagnitude : Rat := ((36389522227571708549 : Rat) / 3962200579687500000)
def q11EdgeS004G015082F04AtanReduced : Rat := ((3962200579687500000 : Rat) / 36389522227571708549)
def q11EdgeS004G015082F04AtanRatio : Rat := ((3962200579687500000 : Rat) / 36389522227571708549)
def q11EdgeS004G015082F04AtanDown : Rat := ((59859065773 : Rat) / 549755813888)
def q11EdgeS004G015082F04AtanUp : Rat := ((119718131547 : Rat) / 1099511627776)
def q11EdgeS004G015082F04AtanIndex : Nat := 0
theorem q11EdgeS004G015082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082F04AtanArgument = q11EdgeS004G015082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082F04AtanArgument = N3.frac (36389522227571708549) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (36389522227571708549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36389522227571708549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082F04AtanMagnitude = N3.frac (36389522227571708549) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36389522227571708549 : Int) * 3962200579687500000 = (36389522227571708549 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082F04AtanArgument = q11EdgeS004G015082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082F04AtanMagnitude = q11EdgeS004G015082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G015082F04AtanMagnitude = N3.frac (36389522227571708549) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (36389522227571708549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32427321647884208548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (36389522227571708549 : Int) = (3962200579687500000 : Int) * 1 * (36389522227571708549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082F04AtanMagnitude) = N3.frac (3962200579687500000) (36389522227571708549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082F04AtanReduced = N3.frac (3962200579687500000) (36389522227571708549) := rfl
  have hInt14 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 36389522227571708549 = (3962200579687500000 : Int) * 36389522227571708549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082F04AtanMagnitude) = q11EdgeS004G015082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082F04AtanIndex_exact : atIdx q11EdgeS004G015082F04AtanReduced = q11EdgeS004G015082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G015082F04AtanReduced = N3.frac (3962200579687500000) (36389522227571708549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36389522227571708549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36389522227571708548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3962200579687500000 : Int) * 8 < (1 : Int) * 36389522227571708549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4691917590071708548 rfl
  have hBridge13 : q11EdgeS004G015082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G015082F04AtanIndex]
theorem q11EdgeS004G015082F04AtanRatio_exact : (q11EdgeS004G015082F04AtanReduced - (q11EdgeS004G015082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082F04AtanReduced * ((q11EdgeS004G015082F04AtanIndex : Rat) / 4)) = q11EdgeS004G015082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G015082F04AtanReduced = N3.frac (3962200579687500000) (36389522227571708549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G015082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G015082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G015082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 1 - (0 : Int) * 36389522227571708549) * (36389522227571708549 : Int) = (3962200579687500000 : Int) * 36389522227571708549 * 1 := rfl
  have hBridge16 : (q11EdgeS004G015082F04AtanReduced - ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3962200579687500000) (36389522227571708549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36389522227571708549 * 1 := rfl
  have hBridge22 : (q11EdgeS004G015082F04AtanReduced * ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082F04AtanReduced * ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3962200579687500000 : Int) * 1 * (36389522227571708549 : Int) = (3962200579687500000 : Int) * 36389522227571708549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F04AtanReduced - ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F04AtanReduced * ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3962200579687500000) (36389522227571708549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082F04AtanRatio = N3.frac (3962200579687500000) (36389522227571708549) := rfl
  have hInt35 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36389522227571708549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3962200579687500000 : Int) * 36389522227571708549 = (3962200579687500000 : Int) * 36389522227571708549 := rfl
  have hBridge38 : ((q11EdgeS004G015082F04AtanReduced - ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F04AtanReduced * ((q11EdgeS004G015082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082F04AtanDown_exact : rdn q11EdgeS004G015082F04AtanRatio = q11EdgeS004G015082F04AtanDown := by
  have hBridge1 : q11EdgeS004G015082F04AtanRatio = N3.frac (3962200579687500000) (36389522227571708549) := rfl
  have hInt2 : 0 < (36389522227571708549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119718131546 : Int) * 36389522227571708549 ≤ (3962200579687500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10693174182845213246 rfl
  have hInt4 : (3962200579687500000 : Int) * 1099511627776 < ((119718131546 : Int)+1) * 36389522227571708549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25696348044726495302 rfl
  have hBridge5 : (rdn q11EdgeS004G015082F04AtanRatio) = N3.frac (119718131546) 1099511627776 := root129_rdn_cert (119718131546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119718131546 : Int) * 549755813888 = (59859065773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082F04AtanRatio) = q11EdgeS004G015082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082F04AtanUp_exact : rup q11EdgeS004G015082F04AtanRatio = q11EdgeS004G015082F04AtanUp := by
  have hBridge1 : q11EdgeS004G015082F04AtanRatio = N3.frac (3962200579687500000) (36389522227571708549) := rfl
  have hInt2 : 0 < (36389522227571708549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119718131547 : Int)-1) * 36389522227571708549 < (3962200579687500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10693174182845213245 rfl
  have hInt4 : (3962200579687500000 : Int) * 1099511627776 ≤ (119718131547 : Int) * 36389522227571708549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25696348044726495303 rfl
  have hBridge5 : (rup q11EdgeS004G015082F04AtanRatio) = N3.frac (119718131547) 1099511627776 := root129_rup_cert (119718131547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F04AtanUp = N3.frac (119718131547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119718131547 : Int) * 1099511627776 = (119718131547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082F04AtanRatio) = q11EdgeS004G015082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082F04AtanH0 : Rat := ((8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G015082F04AtanH1 : Rat := ((9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G015082F04AtanH2 : Rat := ((18971109319253066210537622097300185659035622618187084247075595655128926237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G015082F04AtanH3 : Rat := ((8960464770654605645126709925153252638997691214895 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G015082F04AtanH4 : Rat := ((3292298034143283169654223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G015082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F04AtanP1 : Rat := ((3583107755216340087529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G015082F04AtanP2 : Rat := ((12838661185491479715731880408262055381325841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G015082F04AtanP3 : Rat := ((46002306460329531540488497818161499754887276384962432914009536889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G015082F04AtanP4 : Rat := ((164831221035845487324405006040207897439565983548617484176506007206928087935907014357281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G015082F04AtanP5 : Rat := ((590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G015082F04AtanP6 : Rat := ((2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G015082F04AtanH6_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 6 0 = q11EdgeS004G015082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082F04AtanH5_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 5 1 = q11EdgeS004G015082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3583107755216340087529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH6)) = q11EdgeS004G015082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F04AtanDown ^ 2) 5 0 q11EdgeS004G015082F04AtanH6 q11EdgeS004G015082F04AtanH5 q11EdgeS004G015082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f54e41535d85ba4 : q11EdgeS004G015082F04AtanH4 = N3.frac (3292298034143283169654223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanH4_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 4 2 = q11EdgeS004G015082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH4 = N3.frac (3292298034143283169654223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f54e41535d85ba4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3583107755216340087529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3583107755216340087529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH5) = N3.frac (-3583107755216340087529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3583107755216340087529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292298034143283169654223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH5)) = N3.frac (3292298034143283169654223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292298034143283169654223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292298034143283169654223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH5)) = q11EdgeS004G015082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F04AtanDown ^ 2) 4 1 q11EdgeS004G015082F04AtanH5 q11EdgeS004G015082F04AtanH4 q11EdgeS004G015082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f513742cb0f2b1e : q11EdgeS004G015082F04AtanH3 = N3.frac (8960464770654605645126709925153252638997691214895) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanH3_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 3 3 = q11EdgeS004G015082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH3 = N3.frac (8960464770654605645126709925153252638997691214895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1f513742cb0f2b1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F04AtanH4 = N3.frac (3292298034143283169654223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f54e41535d85ba4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3583107755216340087529 : Int) * (3292298034143283169654223 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11796658618622308751227139611249792160484484967 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH4) = N3.frac (-11796658618622308751227139611249792160484484967) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11796658618622308751227139611249792160484484967 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8960464770654605645126709925153252638997691214895 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH4)) = N3.frac (8960464770654605645126709925153252638997691214895) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8960464770654605645126709925153252638997691214895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8960464770654605645126709925153252638997691214895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH4)) = q11EdgeS004G015082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F04AtanDown ^ 2) 3 2 q11EdgeS004G015082F04AtanH4 q11EdgeS004G015082F04AtanH3 q11EdgeS004G015082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_34e2b131f87695aa : q11EdgeS004G015082F04AtanH2 = N3.frac (18971109319253066210537622097300185659035622618187084247075595655128926237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanH2_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 2 4 = q11EdgeS004G015082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH2 = N3.frac (18971109319253066210537622097300185659035622618187084247075595655128926237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34e2b131f87695aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F04AtanH3 = N3.frac (8960464770654605645126709925153252638997691214895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1f513742cb0f2b1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3583107755216340087529 : Int) * (8960464770654605645126709925153252638997691214895 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-32106310810075321646304230586345779031770290533845456766984298648544455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH3) = N3.frac (-32106310810075321646304230586345779031770290533845456766984298648544455) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-32106310810075321646304230586345779031770290533845456766984298648544455 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18971109319253066210537622097300185659035622618187084247075595655128926237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH3)) = N3.frac (18971109319253066210537622097300185659035622618187084247075595655128926237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18971109319253066210537622097300185659035622618187084247075595655128926237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18971109319253066210537622097300185659035622618187084247075595655128926237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH3)) = q11EdgeS004G015082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F04AtanDown ^ 2) 2 3 q11EdgeS004G015082F04AtanH3 q11EdgeS004G015082F04AtanH2 q11EdgeS004G015082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_068a3e32a96f35c9 : q11EdgeS004G015082F04AtanH1 = N3.frac (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanH1_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 1 5 = q11EdgeS004G015082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH1 = N3.frac (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_068a3e32a96f35c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F04AtanH2 = N3.frac (18971109319253066210537622097300185659035622618187084247075595655128926237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34e2b131f87695aa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3583107755216340087529 : Int) * (18971109319253066210537622097300185659035622618187084247075595655128926237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-67975528926872643797155252404985001304507771944543262753482508816446392550928071934892364598373 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH2) = N3.frac (-67975528926872643797155252404985001304507771944543262753482508816446392550928071934892364598373) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-67975528926872643797155252404985001304507771944543262753482508816446392550928071934892364598373 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH2)) = N3.frac (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH2)) = q11EdgeS004G015082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F04AtanDown ^ 2) 1 4 q11EdgeS004G015082F04AtanH2 q11EdgeS004G015082F04AtanH1 q11EdgeS004G015082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03c942091332e397 : q11EdgeS004G015082F04AtanH0 = N3.frac (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanH0_exact : hsum (-q11EdgeS004G015082F04AtanDown ^ 2) 0 6 = q11EdgeS004G015082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge8 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (-3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F04AtanH0 = N3.frac (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_03c942091332e397
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F04AtanH1 = N3.frac (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_068a3e32a96f35c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3583107755216340087529 : Int) * (9568997230794420892008509085977173953250663022281761226656021620225209010873446284614018613572507 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-34286748187303172007364530061934760857149551733571823838607223685951653378650962820081108157961274719332496391767965203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH1) = N3.frac (-34286748187303172007364530061934760857149551733571823838607223685951653378650962820081108157961274719332496391767965203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-34286748187303172007364530061934760857149551733571823838607223685951653378650962820081108157961274719332496391767965203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH1)) = N3.frac (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F04AtanDown ^ 2)) * q11EdgeS004G015082F04AtanH1)) = q11EdgeS004G015082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F04AtanDown ^ 2) 0 5 q11EdgeS004G015082F04AtanH1 q11EdgeS004G015082F04AtanH0 q11EdgeS004G015082F04AtanH1_exact hBridge33
theorem q11EdgeS004G015082F04AtanP0_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5e3ea9a6a897445 : q11EdgeS004G015082F04AtanP1 = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanP1_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP1 = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5e3ea9a6a897445
  have hBridge2 : q11EdgeS004G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge10 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3583107755216340087529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04AtanP0 * (q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3583107755216340087529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3583107755216340087529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F04AtanP0 * (q11EdgeS004G015082F04AtanDown ^ 2)) = q11EdgeS004G015082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04AtanDown ^ 2) 0 q11EdgeS004G015082F04AtanP0 q11EdgeS004G015082F04AtanP1 q11EdgeS004G015082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eeef6aa5bbf2cab6 : q11EdgeS004G015082F04AtanP2 = N3.frac (12838661185491479715731880408262055381325841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanP2_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP2 = N3.frac (12838661185491479715731880408262055381325841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eeef6aa5bbf2cab6
  have hBridge2 : q11EdgeS004G015082F04AtanP1 = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5e3ea9a6a897445
  have hBridge3 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge10 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3583107755216340087529 : Int) * (3583107755216340087529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12838661185491479715731880408262055381325841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04AtanP1 * (q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (12838661185491479715731880408262055381325841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12838661185491479715731880408262055381325841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12838661185491479715731880408262055381325841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F04AtanP1 * (q11EdgeS004G015082F04AtanDown ^ 2)) = q11EdgeS004G015082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04AtanDown ^ 2) 1 q11EdgeS004G015082F04AtanP1 q11EdgeS004G015082F04AtanP2 q11EdgeS004G015082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5254c1ec08328bd4 : q11EdgeS004G015082F04AtanP3 = N3.frac (46002306460329531540488497818161499754887276384962432914009536889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanP3_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP3 = N3.frac (46002306460329531540488497818161499754887276384962432914009536889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5254c1ec08328bd4
  have hBridge2 : q11EdgeS004G015082F04AtanP2 = N3.frac (12838661185491479715731880408262055381325841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eeef6aa5bbf2cab6
  have hBridge3 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge10 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12838661185491479715731880408262055381325841 : Int) * (3583107755216340087529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (46002306460329531540488497818161499754887276384962432914009536889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04AtanP2 * (q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (46002306460329531540488497818161499754887276384962432914009536889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46002306460329531540488497818161499754887276384962432914009536889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (46002306460329531540488497818161499754887276384962432914009536889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F04AtanP2 * (q11EdgeS004G015082F04AtanDown ^ 2)) = q11EdgeS004G015082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04AtanDown ^ 2) 2 q11EdgeS004G015082F04AtanP2 q11EdgeS004G015082F04AtanP3 q11EdgeS004G015082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec9ad0f54a12261f : q11EdgeS004G015082F04AtanP4 = N3.frac (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanP4_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP4 = N3.frac (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec9ad0f54a12261f
  have hBridge2 : q11EdgeS004G015082F04AtanP3 = N3.frac (46002306460329531540488497818161499754887276384962432914009536889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5254c1ec08328bd4
  have hBridge3 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge10 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46002306460329531540488497818161499754887276384962432914009536889 : Int) * (3583107755216340087529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04AtanP3 * (q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F04AtanP3 * (q11EdgeS004G015082F04AtanDown ^ 2)) = q11EdgeS004G015082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04AtanDown ^ 2) 3 q11EdgeS004G015082F04AtanP3 q11EdgeS004G015082F04AtanP4 q11EdgeS004G015082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3dd7bb8bec785e9 : q11EdgeS004G015082F04AtanP5 = N3.frac (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanP5_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP5 = N3.frac (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3dd7bb8bec785e9
  have hBridge2 : q11EdgeS004G015082F04AtanP4 = N3.frac (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec9ad0f54a12261f
  have hBridge3 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge10 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164831221035845487324405006040207897439565983548617484176506007206928087935907014357281 : Int) * (3583107755216340087529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04AtanP4 * (q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F04AtanP4 * (q11EdgeS004G015082F04AtanDown ^ 2)) = q11EdgeS004G015082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04AtanDown ^ 2) 4 q11EdgeS004G015082F04AtanP4 q11EdgeS004G015082F04AtanP5 q11EdgeS004G015082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_33e725bd7267d92c : q11EdgeS004G015082F04AtanP6 = N3.frac (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanP6_exact : (q11EdgeS004G015082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G015082F04AtanP6 = N3.frac (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33e725bd7267d92c
  have hBridge2 : q11EdgeS004G015082F04AtanP5 = N3.frac (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3dd7bb8bec785e9
  have hBridge3 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59859065773 : Int) * (59859065773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3583107755216340087529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F04AtanDown ^ 2) = (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanDown) := pow_two q11EdgeS004G015082F04AtanDown
  have hBridge10 : (q11EdgeS004G015082F04AtanDown ^ 2) = N3.frac (3583107755216340087529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (590608026395316699400236536677772198152537869712686486950107343780915003695011493461732624242214231218448649 : Int) * (3583107755216340087529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F04AtanP5 * (q11EdgeS004G015082F04AtanDown ^ 2)) = N3.frac (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F04AtanP5 * (q11EdgeS004G015082F04AtanDown ^ 2)) = q11EdgeS004G015082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F04AtanDown ^ 2) 5 q11EdgeS004G015082F04AtanP5 q11EdgeS004G015082F04AtanP6 q11EdgeS004G015082F04AtanP5_exact hBridge19
def q11EdgeS004G015082F04AtanSeries : QI := ⟨((157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Rat) / (3465 * 2 ^ 507)), ((157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G015082F04AtanShifted : QI := ⟨((157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Rat) / (3465 * 2 ^ 507)), ((157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G015082F04AtanPositive : QI := ⟨((40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267 : Rat) / (66089630126953125 * 2 ^ 507)), ((40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS004G015082F04AtanValue : QI := ⟨((100491278999 : Rat) / 68719476736), ((803930231993 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ab89d2bab3961b94 : q11EdgeS004G015082F04AtanSeries.lo = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c841b4facb2aa6e : q11EdgeS004G015082F04AtanSeries.hi = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanSeries_exact : atser q11EdgeS004G015082F04AtanRatio = q11EdgeS004G015082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082F04AtanRatio q11EdgeS004G015082F04AtanDown q11EdgeS004G015082F04AtanUp q11EdgeS004G015082F04AtanH0 q11EdgeS004G015082F04AtanP6 q11EdgeS004G015082F04AtanSeries
    q11EdgeS004G015082F04AtanDown_exact q11EdgeS004G015082F04AtanUp_exact q11EdgeS004G015082F04AtanH0_exact q11EdgeS004G015082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04AtanDown = N3.frac (59859065773) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082F04AtanUp = N3.frac (119718131547) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082F04AtanH0 = N3.frac (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_03c942091332e397
  have hBridge7 : q11EdgeS004G015082F04AtanP6 = N3.frac (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33e725bd7267d92c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (59859065773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59859065773 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G015082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59859065773 : Int) * (8703502145925136538107635402545913036557333428884845629245606321639579606668570462367146576525317617785945326738671550957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (520983507408379391968590468514499140107623575205109592563964321178288188875643428718720048198560765082764575948232115951378984094761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanH0) = N3.frac (520983507408379391968590468514499140107623575205109592563964321178288188875643428718720048198560765082764575948232115951378984094761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59859065773 : Int) * (2116212199670076153427684140508390053471928170115749348101765714252369309744958182735954106574951057390741947379741620044251798321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (126674485249676097367946584365760693869115135344090173251205466586868898033110061715526029957379447098608319989474058641974443566270269967133 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) = N3.frac (126674485249676097367946584365760693869115135344090173251205466586868898033110061715526029957379447098608319989474058641974443566270269967133) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (126674485249676097367946584365760693869115135344090173251205466586868898033110061715526029957379447098608319989474058641974443566270269967133 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9744191173052007489842044951212361066855010411083859480861958968220684464085389362732771535183034392200639999190312203228803351251559228241 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) / (13 : Rat)) = N3.frac (9744191173052007489842044951212361066855010411083859480861958968220684464085389362732771535183034392200639999190312203228803351251559228241) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((520983507408379391968590468514499140107623575205109592563964321178288188875643428718720048198560765082764575948232115951378984094761 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (9744191173052007489842044951212361066855010411083859480861958968220684464085389362732771535183034392200639999190312203228803351251559228241 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanH0) - ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) / (13 : Rat))) = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((520983507408379391968590468514499140107623575205109592563964321178288188875643428718720048198560765082764575948232115951378984094761 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (9744191173052007489842044951212361066855010411083859480861958968220684464085389362732771535183034392200639999190312203228803351251559228241 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (157457603424878585395487477735047629045644834581171427878832268615188811258886376159352631944023294810704461101843648260905277406392679654477610810104841049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanH0) + ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) / (13 : Rat))) = N3.frac (157457603424878585395487477735047629045644834581171427878832268615188811258886376159352631944023294810704461101843648260905277406392679654477610810104841049) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((119718131547 : Int) * 549755813888 - (59859065773 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G015082F04AtanUp - q11EdgeS004G015082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((157457603424878585395487477735047629045644834581171427878832268615188811258886376159352631944023294810704461101843648260905277406392679654477610810104841049 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanH0) + ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F04AtanUp - q11EdgeS004G015082F04AtanDown)) = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G015082F04AtanSeries.lo = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab89d2bab3961b94
  have hBridge52 : q11EdgeS004G015082F04AtanSeries.hi = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c841b4facb2aa6e
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanH0) - ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) / (13 : Rat))) = q11EdgeS004G015082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanH0) + ((q11EdgeS004G015082F04AtanDown * q11EdgeS004G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F04AtanUp - q11EdgeS004G015082F04AtanDown)) = q11EdgeS004G015082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c24e82bf6a2a83c9 : q11EdgeS004G015082F04AtanShifted.lo = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94ca15a1b91bfdce : q11EdgeS004G015082F04AtanShifted.hi = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanShifted_exact : atanS q11EdgeS004G015082F04AtanReduced = q11EdgeS004G015082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082F04AtanReduced q11EdgeS004G015082F04AtanRatio q11EdgeS004G015082F04AtanIndex q11EdgeS004G015082F04AtanSeries q11EdgeS004G015082F04AtanShifted
    q11EdgeS004G015082F04AtanIndex_exact q11EdgeS004G015082F04AtanRatio_exact q11EdgeS004G015082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04AtanSeries.lo = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab89d2bab3961b94
  have hBridge5 : q11EdgeS004G015082F04AtanSeries.hi = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c841b4facb2aa6e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G015082F04AtanSeries.lo) = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G015082F04AtanSeries.hi) = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G015082F04AtanShifted.lo = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c24e82bf6a2a83c9
  have hBridge17 : q11EdgeS004G015082F04AtanShifted.hi = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94ca15a1b91bfdce
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G015082F04AtanSeries.lo) = q11EdgeS004G015082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G015082F04AtanSeries.hi) = q11EdgeS004G015082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G015082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb272735c23118b7 : q11EdgeS004G015082F04AtanPositive.lo = N3.frac (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a0cf626f80b8597 : q11EdgeS004G015082F04AtanPositive.hi = N3.frac (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F04AtanPositive_exact : atanP q11EdgeS004G015082F04AtanMagnitude = q11EdgeS004G015082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082F04AtanMagnitude q11EdgeS004G015082F04AtanReduced q11EdgeS004G015082F04AtanShifted q11EdgeS004G015082F04AtanPositive
    q11EdgeS004G015082F04AtanReduced_exact q11EdgeS004G015082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04AtanMagnitude = N3.frac (36389522227571708549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (36389522227571708549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32427321647884208548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082F04AtanShifted.lo = N3.frac (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c24e82bf6a2a83c9
  have hBridge24 : q11EdgeS004G015082F04AtanShifted.hi = N3.frac (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94ca15a1b91bfdce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (157457603426199002720541788413970631291889136491500882537564461612958217858630262032766998139545372526416741336227046737020471980163764522120278523555316569 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F04AtanShifted.hi) = N3.frac (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (157457603424811058150658227323143023674132932918978122656683457468986437883236606816016520195739556703965642673505697825710888542824304047253437504653130919 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F04AtanShifted.lo) = N3.frac (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082F04AtanPositive.lo = N3.frac (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb272735c23118b7
  have hBridge46 : q11EdgeS004G015082F04AtanPositive.hi = N3.frac (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a0cf626f80b8597
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F04AtanShifted.hi) = q11EdgeS004G015082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F04AtanShifted.lo) = q11EdgeS004G015082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082F04AtanValue_exact : atanI q11EdgeS004G015082F04AtanArgument = q11EdgeS004G015082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082F04AtanArgument q11EdgeS004G015082F04AtanMagnitude q11EdgeS004G015082F04AtanPositive q11EdgeS004G015082F04AtanValue
    q11EdgeS004G015082F04AtanMagnitude_exact q11EdgeS004G015082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04AtanArgument = N3.frac (36389522227571708549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (36389522227571708549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36389522227571708549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F04AtanPositive.lo = N3.frac (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb272735c23118b7
  have hBridge10 : q11EdgeS004G015082F04AtanPositive.hi = N3.frac (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a0cf626f80b8597
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1607860463984 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3999953240257761599802670583238988398607782553618678144365401121457003816940032984620584631735585866440375845114521686176328885684793523440038229953857364784712559624192 rfl
  have hInt13 : (40493904360094582535667942625612246906684164234224986327403176200826341372554815305435539593684513337149295366589913519732882074277332222767652669065047063250410662808267 : Int) * 1099511627776 < ((1607860463984 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23691205100465215889444649483918313999904582411076681952215664773203893655086815972094578624878813314535752964704803621555452837780765282540878147236542635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS004G015082F04AtanPositive.lo) = N3.frac (1607860463984) 1099511627776 := root129_rdn_cert (1607860463984 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1607860463986 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5416102357973036109124741263446896465756902872183911289149339175095276266998772871014384623840733904006686366978874627695268807929905688068402548639099016168480067026943 rfl
  have hInt17 : (40493904360121055477584267853404950379368975884390689981899114111769885387534212166600404405595387172052254015642786634704183911207811991298248090036313639972270811100469 : Int) * 1099511627776 ≤ (1607860463986 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22275055982749941380122578803710405932755462092511448807431726719565621205028076085700778632773665276969442442840450680036512915535653117912513828551300983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS004G015082F04AtanPositive.hi) = N3.frac (1607860463986) 1099511627776 := root129_rup_cert (1607860463986 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082F04AtanValue.lo = N3.frac (100491278999) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G015082F04AtanValue.hi = N3.frac (803930231993) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607860463984 : Int) * 68719476736 = (100491278999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082F04AtanPositive.lo) = q11EdgeS004G015082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607860463986 : Int) * 549755813888 = (803930231993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082F04AtanPositive.hi) = q11EdgeS004G015082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082F04 : EV := ⟨⟨((1920837094963 : Rat) / 274877906944), ((7683348383295 : Rat) / 1099511627776)⟩, ⟨((4169719703317 : Rat) / 2199023255552), ((1042429926089 : Rat) / 549755813888)⟩, ⟨((100491278999 : Rat) / 68719476736), ((803930231993 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G015082F04AtU_exact : edge q11EdgeS004G015082F04U q11EdgeS004G015082Y = q11EdgeS004G015082F04 := by
  refine q11Edge082_exact q11EdgeS004G015082F04U q11EdgeS004G015082Y q11EdgeS004G015082F04LogArgument q11EdgeS004G015082F04AtanArgument q11EdgeS004G015082F04LogValue q11EdgeS004G015082F04AtanValue q11EdgeS004G015082F04
    q11EdgeS004G015082F04LogArgument_exact q11EdgeS004G015082F04AtanArgument_exact q11EdgeS004G015082F04LogValue_exact q11EdgeS004G015082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F04U = N3.frac (36389522227571708549) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (36389522227571708549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36389522227571708549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082F04LogValue.lo = N3.frac (4169719703317) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082F04LogValue.hi = N3.frac (1042429926089) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4169719703317 : Int) * (2199023255552 : Int) = (4169719703317 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) = N3.frac (4169719703317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1042429926089 : Int) * (549755813888 : Int) = (1042429926089 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) = N3.frac (1042429926089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082F04AtanValue.lo = N3.frac (100491278999) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G015082F04AtanValue.hi = N3.frac (803930231993) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4169719703317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1970696447765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) - (1 : Rat)) = N3.frac (1970696447765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36389522227571708549 : Int) * (1970696447765 : Int) * (2417128243343262014297341952000 : Int) = (14342540437948215195865236488597 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) - (1 : Rat))) = N3.frac (14342540437948215195865236488597) (2417128243343262014297341952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18883814401119234486697984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (100491278999 : Int) * (18883814401119234486697984 : Int) = (19908330195168804736640625 : Int) * 1099182665413201 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.lo) = N3.frac (19908330195168804736640625) (18883814401119234486697984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18883814401119234486697984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14342540437948215195865236488597 : Int) * 18883814401119234486697984 + (19908330195168804736640625 : Int) * 2417128243343262014297341952000) * (2417128243343262014297341952000 : Int) = (16890806702929822202155236488597 : Int) * 2417128243343262014297341952000 * 18883814401119234486697984 := rfl
  have hBridge57 : ((q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.lo)) = N3.frac (16890806702929822202155236488597) (2417128243343262014297341952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1042429926089 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (492674112201 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) - (1 : Rat)) = N3.frac (492674112201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (73692934248270183362723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36389522227571708549 : Int) * (492674112201 : Int) * (73692934248270183362723840000 : Int) = (437272574558230424230324314789 : Int) * 5495913327066005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) - (1 : Rat))) = N3.frac (437272574558230424230324314789) (73692934248270183362723840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (803930231993 : Int) * (151070515208953875893583872 : Int) = (159266641561548547922109375 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.hi) = N3.frac (159266641561548547922109375) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73692934248270183362723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((437272574558230424230324314789 : Int) * 151070515208953875893583872 + (159266641561548547922109375 : Int) * 73692934248270183362723840000) * (3021410304179077517871677440000 : Int) = (21113508388118418351885484406349 : Int) * 73692934248270183362723840000 * 151070515208953875893583872 := rfl
  have hBridge77 : ((q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.hi)) = N3.frac (21113508388118418351885484406349) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2417128243343262014297341952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7683348379852 : Int) * 2417128243343262014297341952000 ≤ (16890806702929822202155236488597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2177476333752659930286781366272 rfl
  have hInt80 : (16890806702929822202155236488597 : Int) * 1099511627776 < ((7683348379852 : Int)+1) * 2417128243343262014297341952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239651909590602084010560585727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.lo))) = N3.frac (7683348379852) 1099511627776 := root129_rdn_cert (7683348379852 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3021410304179077517871677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7683348383295 : Int)-1) * 3021410304179077517871677440000 < (21113508388118418351885484406349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164121128504867995201331789823 rfl
  have hInt84 : (21113508388118418351885484406349 : Int) * 1099511627776 ≤ (7683348383295 : Int) * 3021410304179077517871677440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2857289175674209522670345650176 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.hi))) = N3.frac (7683348383295) 1099511627776 := root129_rup_cert (7683348383295 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082F04.g.lo = N3.frac (1920837094963) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7683348379852 : Int) * 274877906944 = (1920837094963 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.lo))) = q11EdgeS004G015082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082F04.g.hi = N3.frac (7683348383295) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7683348383295 : Int) * 1099511627776 = (7683348383295 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F04AtanValue.hi))) = q11EdgeS004G015082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082F04.l.lo = N3.frac (4169719703317) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4169719703317 : Int) * 2199023255552 = (4169719703317 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.lo) = q11EdgeS004G015082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082F04.l.hi = N3.frac (1042429926089) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1042429926089 : Int) * 549755813888 = (1042429926089 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F04LogValue.hi) = q11EdgeS004G015082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082F04.a.lo = N3.frac (100491278999) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100491278999 : Int) * 68719476736 = (100491278999 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G015082F04AtanValue.lo = q11EdgeS004G015082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082F04.a.hi = N3.frac (803930231993) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803930231993 : Int) * 549755813888 = (803930231993 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G015082F04AtanValue.hi = q11EdgeS004G015082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082F04_exact : edge (q11EdgeS004G015082X + frequencyEdge 4) q11EdgeS004G015082Y = q11EdgeS004G015082F04 := by
  rw [q11EdgeS004G015082F04U_exact]
  exact q11EdgeS004G015082F04AtU_exact

end Li2Lean.P0.Q11Data
end
