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
def q11EdgeS004G015082F01U : Rat := ((19901782246373693549 : Rat) / 5495913327066005000)
def q11EdgeS004G015082F01LogArgument : Rat := ((411779970015751100831603165226564215401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082F01AtanArgument : Rat := ((19901782246373693549 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082F01U_exact : q11EdgeS004G015082X + frequencyEdge 1 = q11EdgeS004G015082F01U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 2 + (3 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (19901782246373693549 : Int) * 5495913327066005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G015082X + frequencyEdge 1) = N3.frac (19901782246373693549) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082F01U = N3.frac (19901782246373693549) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19901782246373693549 : Int) * 5495913327066005000 = (19901782246373693549 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X + frequencyEdge 1) = q11EdgeS004G015082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082F01LogArgument_exact : q11EdgeS004G015082F01U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082F01LogArgument := by
  have hBridge1 : q11EdgeS004G015082F01U = N3.frac (19901782246373693549) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19901782246373693549 : Int) * (19901782246373693549 : Int) * (30205063298621724447301626660025000000 : Int) = (396080936582075139794005508976564215401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082F01U * q11EdgeS004G015082F01U) = N3.frac (396080936582075139794005508976564215401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01U ^ 2) = (q11EdgeS004G015082F01U * q11EdgeS004G015082F01U) := pow_two q11EdgeS004G015082F01U
  have hBridge8 : (q11EdgeS004G015082F01U ^ 2) = N3.frac (396080936582075139794005508976564215401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((396080936582075139794005508976564215401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (411779970015751100831603165226564215401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082F01U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (411779970015751100831603165226564215401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082F01LogArgument = N3.frac (411779970015751100831603165226564215401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (411779970015751100831603165226564215401 : Int) * 30205063298621724447301626660025000000 = (411779970015751100831603165226564215401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082F01U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082F01AtanArgument_exact : q11EdgeS004G015082F01U / q11EdgeS004G015082Y = q11EdgeS004G015082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G015082F01U = N3.frac (19901782246373693549) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19901782246373693549 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (19901782246373693549 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082F01U / q11EdgeS004G015082Y) = N3.frac (19901782246373693549) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082F01AtanArgument = N3.frac (19901782246373693549) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19901782246373693549 : Int) * 3962200579687500000 = (19901782246373693549 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082F01U / q11EdgeS004G015082Y) = q11EdgeS004G015082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082F01LogK : Int := 4
def q11EdgeS004G015082F01LogDown : Rat := ((936839753987 : Rat) / 1099511627776)
def q11EdgeS004G015082F01LogUp : Rat := ((234209938497 : Rat) / 274877906944)
def q11EdgeS004G015082F01LogY : Rat := ((-162671873789 : Rat) / 2036351381763)
theorem q11EdgeS004G015082F01LogK_exact : logRed q11EdgeS004G015082F01LogArgument = q11EdgeS004G015082F01LogK := by
  have hBridge1 : q11EdgeS004G015082F01LogArgument = N3.frac (411779970015751100831603165226564215401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8072438988368318447082387242168944601 : Int) * 411779970015751100831603165226564215401 + (-110050048620026087187145055717112467752 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082F01LogArgument.num = (411779970015751100831603165226564215401 : Int) ∧ q11EdgeS004G015082F01LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (8072438988368318447082387242168944601) (-110050048620026087187145055717112467752) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 411779970015751100831603165226564215401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (411779970015751100831603165226564215401 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 411779970015751100831603165226564215401 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (483281012777947591156826026560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (411779970015751100831603165226564215401 : Int) * 1 * (483281012777947591156826026560400000000 : Int) = (411779970015751100831603165226564215401 : Int) * 30205063298621724447301626660025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082F01LogArgument / pow2z (4 : Int)) = N3.frac (411779970015751100831603165226564215401) (483281012777947591156826026560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (483281012777947591156826026560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483281012777947591156826026560399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (411779970015751100831603165226564215401 : Int) * 3 ≤ (4 : Int) * 483281012777947591156826026560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697784141064537062132494610561907353797 rfl
  have hBridge42 : (q11EdgeS004G015082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (483281012777947591156826026560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483281012777947591156826026560399999999 rfl
  have hInt45 : (2 : Int) * 483281012777947591156826026560400000000 ≤ (411779970015751100831603165226564215401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268777884491358120181157442558892646203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 124 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G015082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 411779970015751100831603165226564215401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G015082F01LogDown_exact : rdn (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK) = q11EdgeS004G015082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogArgument = N3.frac (411779970015751100831603165226564215401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (483281012777947591156826026560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (411779970015751100831603165226564215401 : Int) * 1 * (483281012777947591156826026560400000000 : Int) = (411779970015751100831603165226564215401 : Int) * 30205063298621724447301626660025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK) = N3.frac (411779970015751100831603165226564215401) (483281012777947591156826026560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (483281012777947591156826026560400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (936839753987 : Int) * 483281012777947591156826026560400000000 ≤ (411779970015751100831603165226564215401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90340476479752003329636515030998578176 rfl
  have hInt18 : (411779970015751100831603165226564215401 : Int) * 1099511627776 < ((936839753987 : Int)+1) * 483281012777947591156826026560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392940536298195587827189511529401421823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK)) = N3.frac (936839753987) 1099511627776 := root129_rdn_cert (936839753987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F01LogDown = N3.frac (936839753987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (936839753987 : Int) * 1099511627776 = (936839753987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK)) = q11EdgeS004G015082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F01LogUp_exact : rup (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK) = q11EdgeS004G015082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogArgument = N3.frac (411779970015751100831603165226564215401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (483281012777947591156826026560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (411779970015751100831603165226564215401 : Int) * 1 * (483281012777947591156826026560400000000 : Int) = (411779970015751100831603165226564215401 : Int) * 30205063298621724447301626660025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK) = N3.frac (411779970015751100831603165226564215401) (483281012777947591156826026560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (483281012777947591156826026560400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((936839753988 : Int)-1) * 483281012777947591156826026560400000000 < (411779970015751100831603165226564215401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90340476479752003329636515030998578175 rfl
  have hInt18 : (411779970015751100831603165226564215401 : Int) * 1099511627776 ≤ (936839753988 : Int) * 483281012777947591156826026560400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392940536298195587827189511529401421824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK)) = N3.frac (936839753988) 1099511627776 := root129_rup_cert (936839753988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F01LogUp = N3.frac (234209938497) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (936839753988 : Int) * 274877906944 = (234209938497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082F01LogArgument / pow2z q11EdgeS004G015082F01LogK)) = q11EdgeS004G015082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F01LogY_exact : logCoordinate q11EdgeS004G015082F01LogDown = q11EdgeS004G015082F01LogY := by
  have hBridge1 : q11EdgeS004G015082F01LogDown = N3.frac (936839753987) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((936839753987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-162671873789 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082F01LogDown - (1 : Rat)) = N3.frac (-162671873789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((936839753987 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2036351381763 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082F01LogDown + (1 : Rat)) = N3.frac (2036351381763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-162671873789 : Int) * 1099511627776 * (2036351381763 : Int) = (-162671873789 : Int) * 1099511627776 * (2036351381763 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082F01LogDown - (1 : Rat)) / (q11EdgeS004G015082F01LogDown + (1 : Rat))) = N3.frac (-162671873789) (2036351381763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082F01LogDown = ((q11EdgeS004G015082F01LogDown - (1 : Rat)) / (q11EdgeS004G015082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082F01LogDown = N3.frac (-162671873789) (2036351381763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt23 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-162671873789 : Int) * 2036351381763 = (-162671873789 : Int) * 2036351381763 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082F01LogDown = q11EdgeS004G015082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082F01LogH0 : Rat := ((157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316 : Rat) / 157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955)
def q11EdgeS004G015082F01LogH1 : Rat := ((12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041 : Rat) / 37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195)
def q11EdgeS004G015082F01LogH2 : Rat := ((1838529972958349944139437984618259486270198950265256540654796498809715885856 : Rat) / 9150731080457509414783445421025580513596287429098443912910180443838159287155)
def q11EdgeS004G015082F01LogH3 : Rat := ((63364167335684451231757480291135273998141449633485 : Rat) / 441347172880031581605609719426550239332252123962399)
def q11EdgeS004G015082F01LogH4 : Rat := ((1698227988769892302437724 : Rat) / 15204665483362957686289953)
def q11EdgeS004G015082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F01LogP1 : Rat := ((26462138522024345216521 : Rat) / 4146726950008079368988169)
def q11EdgeS004G015082F01LogP2 : Rat := ((700244775158804797467854162533491454371343441 : Rat) / 17195344397923308374244534523112346986970861972561)
def q11EdgeS004G015082F01LogP3 : Rat := ((18529974239576084709221451756009481792001861538348907750008798188761 : Rat) / 71304398029539034400909964319679848157893148798169692827871535926011630809)
def q11EdgeS004G015082F01LogP4 : Rat := ((490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481 : Rat) / 295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721)
def q11EdgeS004G015082F01LogP5 : Rat := ((12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601 : Rat) / 1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849)
def q11EdgeS004G015082F01LogP6 : Rat := ((343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121 : Rat) / 5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481)
theorem q11EdgeS004G015082F01LogH6_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 6 0 = q11EdgeS004G015082F01LogH6 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082F01LogH5_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 5 1 = q11EdgeS004G015082F01LogH5 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26462138522024345216521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4146726950008079368988169 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH6)) = q11EdgeS004G015082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 5 0 q11EdgeS004G015082F01LogH6 q11EdgeS004G015082F01LogH5 q11EdgeS004G015082F01LogH6_exact hBridge32
theorem q11EdgeS004G015082F01LogH4_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 4 2 = q11EdgeS004G015082F01LogH4 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH4 = N3.frac (1698227988769892302437724) (15204665483362957686289953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45613996450088873058869859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26462138522024345216521 : Int) * (1 : Int) * (45613996450088873058869859 : Int) = (26462138522024345216521 : Int) * 4146726950008079368988169 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH5) = N3.frac (26462138522024345216521) (45613996450088873058869859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45613996450088873058869859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15204665483362957686289953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45613996450088873058869859 + (26462138522024345216521 : Int) * 9) * (15204665483362957686289953 : Int) = (1698227988769892302437724 : Int) * 9 * 45613996450088873058869859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH5)) = N3.frac (1698227988769892302437724) (15204665483362957686289953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15204665483362957686289953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15204665483362957686289953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1698227988769892302437724 : Int) * 15204665483362957686289953 = (1698227988769892302437724 : Int) * 15204665483362957686289953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH5)) = q11EdgeS004G015082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 4 1 q11EdgeS004G015082F01LogH5 q11EdgeS004G015082F01LogH4 q11EdgeS004G015082F01LogH5_exact hBridge32
theorem q11EdgeS004G015082F01LogH3_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 3 3 = q11EdgeS004G015082F01LogH3 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH3 = N3.frac (63364167335684451231757480291135273998141449633485) (441347172880031581605609719426550239332252123962399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F01LogH4 = N3.frac (1698227988769892302437724) (15204665483362957686289953) := rfl
  have hInt19 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15204665483362957686289953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63049596125718797372229959918078605618893160566057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26462138522024345216521 : Int) * (1698227988769892302437724 : Int) * (63049596125718797372229959918078605618893160566057 : Int) = (44938744280807694218217196150952625606898438204 : Int) * 4146726950008079368988169 * 15204665483362957686289953 := rfl
  have hBridge23 : ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH4) = N3.frac (44938744280807694218217196150952625606898438204) (63049596125718797372229959918078605618893160566057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63049596125718797372229959918078605618893160566057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (441347172880031581605609719426550239332252123962399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63049596125718797372229959918078605618893160566057 + (44938744280807694218217196150952625606898438204 : Int) * 7) * (441347172880031581605609719426550239332252123962399 : Int) = (63364167335684451231757480291135273998141449633485 : Int) * 7 * 63049596125718797372229959918078605618893160566057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH4)) = N3.frac (63364167335684451231757480291135273998141449633485) (441347172880031581605609719426550239332252123962399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (441347172880031581605609719426550239332252123962399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (441347172880031581605609719426550239332252123962399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63364167335684451231757480291135273998141449633485 : Int) * 441347172880031581605609719426550239332252123962399 = (63364167335684451231757480291135273998141449633485 : Int) * 441347172880031581605609719426550239332252123962399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH4)) = q11EdgeS004G015082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 3 2 q11EdgeS004G015082F01LogH4 q11EdgeS004G015082F01LogH3 q11EdgeS004G015082F01LogH4_exact hBridge32
theorem q11EdgeS004G015082F01LogH2_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 2 4 = q11EdgeS004G015082F01LogH2 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH2 = N3.frac (1838529972958349944139437984618259486270198950265256540654796498809715885856) (9150731080457509414783445421025580513596287429098443912910180443838159287155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F01LogH3 = N3.frac (63364167335684451231757480291135273998141449633485) (441347172880031581605609719426550239332252123962399) := rfl
  have hInt19 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (441347172880031581605609719426550239332252123962399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1830146216091501882956689084205116102719257485819688782582036088767631857431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26462138522024345216521 : Int) * (63364167335684451231757480291135273998141449633485 : Int) * (1830146216091501882956689084205116102719257485819688782582036088767631857431 : Int) = (1676751373369612236549780082628676710188292889113551614552082008416805685 : Int) * 4146726950008079368988169 * 441347172880031581605609719426550239332252123962399 := rfl
  have hBridge23 : ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH3) = N3.frac (1676751373369612236549780082628676710188292889113551614552082008416805685) (1830146216091501882956689084205116102719257485819688782582036088767631857431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1830146216091501882956689084205116102719257485819688782582036088767631857431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9150731080457509414783445421025580513596287429098443912910180443838159287155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1830146216091501882956689084205116102719257485819688782582036088767631857431 + (1676751373369612236549780082628676710188292889113551614552082008416805685 : Int) * 5) * (9150731080457509414783445421025580513596287429098443912910180443838159287155 : Int) = (1838529972958349944139437984618259486270198950265256540654796498809715885856 : Int) * 5 * 1830146216091501882956689084205116102719257485819688782582036088767631857431 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH3)) = N3.frac (1838529972958349944139437984618259486270198950265256540654796498809715885856) (9150731080457509414783445421025580513596287429098443912910180443838159287155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9150731080457509414783445421025580513596287429098443912910180443838159287155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9150731080457509414783445421025580513596287429098443912910180443838159287155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1838529972958349944139437984618259486270198950265256540654796498809715885856 : Int) * 9150731080457509414783445421025580513596287429098443912910180443838159287155 = (1838529972958349944139437984618259486270198950265256540654796498809715885856 : Int) * 9150731080457509414783445421025580513596287429098443912910180443838159287155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH3)) = q11EdgeS004G015082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 2 3 q11EdgeS004G015082F01LogH3 q11EdgeS004G015082F01LogH2 q11EdgeS004G015082F01LogH3_exact hBridge32
theorem q11EdgeS004G015082F01LogH1_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 1 5 = q11EdgeS004G015082F01LogH1 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH1 = N3.frac (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041) (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F01LogH2 = N3.frac (1838529972958349944139437984618259486270198950265256540654796498809715885856) (9150731080457509414783445421025580513596287429098443912910180443838159287155) := rfl
  have hInt19 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9150731080457509414783445421025580513596287429098443912910180443838159287155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26462138522024345216521 : Int) * (1838529972958349944139437984618259486270198950265256540654796498809715885856 : Int) * (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) = (48651434821317529768640789336501850688973345137141617442827704116089162350866127796851657641426976 : Int) * 4146726950008079368988169 * 9150731080457509414783445421025580513596287429098443912910180443838159287155 := rfl
  have hBridge23 : ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH2) = N3.frac (48651434821317529768640789336501850688973345137141617442827704116089162350866127796851657641426976) (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 + (48651434821317529768640789336501850688973345137141617442827704116089162350866127796851657641426976 : Int) * 3) * (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) = (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041 : Int) * 3 * 37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH2)) = N3.frac (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041) (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041 : Int) * 37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 = (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041 : Int) * 37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH2)) = q11EdgeS004G015082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 1 4 q11EdgeS004G015082F01LogH2 q11EdgeS004G015082F01LogH1 q11EdgeS004G015082F01LogH2_exact hBridge32
theorem q11EdgeS004G015082F01LogH0_exact : hsum (q11EdgeS004G015082F01LogY ^ 2) 0 6 = q11EdgeS004G015082F01LogH0 := by
  have hBridge1 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt2 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge6 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge8 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F01LogH0 = N3.frac (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316) (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F01LogH1 = N3.frac (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041) (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195) := rfl
  have hInt19 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26462138522024345216521 : Int) * (12697179162691219114125895505733497874651003206077518903056657092433155187739912543657069305197650041 : Int) * (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) = (335994513842096130086975221034415914710347542048170489473120571575025295329142217312183462994203445191228319222948529527361 : Int) * 4146726950008079368988169 * 37945583183609704753071764149190988071886089582821131856841488164951198076167139247580652942668669195 := rfl
  have hBridge23 : ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH1) = N3.frac (335994513842096130086975221034415914710347542048170489473120571575025295329142217312183462994203445191228319222948529527361) (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 + (335994513842096130086975221034415914710347542048170489473120571575025295329142217312183462994203445191228319222948529527361 : Int) * 1) * (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) = (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316 : Int) * 1 * 157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH1)) = N3.frac (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316) (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316 : Int) * 157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 = (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316 : Int) * 157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F01LogY ^ 2) * q11EdgeS004G015082F01LogH1)) = q11EdgeS004G015082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 0 5 q11EdgeS004G015082F01LogH1 q11EdgeS004G015082F01LogH0 q11EdgeS004G015082F01LogH1_exact hBridge32
theorem q11EdgeS004G015082F01LogP0_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F01LogP0 := by
  have hBridge1 : q11EdgeS004G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082F01LogP1_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F01LogP1 := by
  have hBridge1 : q11EdgeS004G015082F01LogP1 = N3.frac (26462138522024345216521) (4146726950008079368988169) := rfl
  have hBridge2 : q11EdgeS004G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt4 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge8 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge10 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26462138522024345216521 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 1 * 4146726950008079368988169 := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogP0 * (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26462138522024345216521 : Int) * 4146726950008079368988169 = (26462138522024345216521 : Int) * 4146726950008079368988169 := rfl
  have hBridge19 : (q11EdgeS004G015082F01LogP0 * (q11EdgeS004G015082F01LogY ^ 2)) = q11EdgeS004G015082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 0 q11EdgeS004G015082F01LogP0 q11EdgeS004G015082F01LogP1 q11EdgeS004G015082F01LogP0_exact hBridge19
theorem q11EdgeS004G015082F01LogP2_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F01LogP2 := by
  have hBridge1 : q11EdgeS004G015082F01LogP2 = N3.frac (700244775158804797467854162533491454371343441) (17195344397923308374244534523112346986970861972561) := rfl
  have hBridge2 : q11EdgeS004G015082F01LogP1 = N3.frac (26462138522024345216521) (4146726950008079368988169) := rfl
  have hBridge3 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt4 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge8 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge10 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge9.trans hBridge8
  have hInt11 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17195344397923308374244534523112346986970861972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26462138522024345216521 : Int) * (26462138522024345216521 : Int) * (17195344397923308374244534523112346986970861972561 : Int) = (700244775158804797467854162533491454371343441 : Int) * 4146726950008079368988169 * 4146726950008079368988169 := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogP1 * (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (700244775158804797467854162533491454371343441) (17195344397923308374244534523112346986970861972561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17195344397923308374244534523112346986970861972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17195344397923308374244534523112346986970861972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700244775158804797467854162533491454371343441 : Int) * 17195344397923308374244534523112346986970861972561 = (700244775158804797467854162533491454371343441 : Int) * 17195344397923308374244534523112346986970861972561 := rfl
  have hBridge19 : (q11EdgeS004G015082F01LogP1 * (q11EdgeS004G015082F01LogY ^ 2)) = q11EdgeS004G015082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 1 q11EdgeS004G015082F01LogP1 q11EdgeS004G015082F01LogP2 q11EdgeS004G015082F01LogP1_exact hBridge19
theorem q11EdgeS004G015082F01LogP3_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F01LogP3 := by
  have hBridge1 : q11EdgeS004G015082F01LogP3 = N3.frac (18529974239576084709221451756009481792001861538348907750008798188761) (71304398029539034400909964319679848157893148798169692827871535926011630809) := rfl
  have hBridge2 : q11EdgeS004G015082F01LogP2 = N3.frac (700244775158804797467854162533491454371343441) (17195344397923308374244534523112346986970861972561) := rfl
  have hBridge3 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt4 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge8 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge10 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge9.trans hBridge8
  have hInt11 : (17195344397923308374244534523112346986970861972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71304398029539034400909964319679848157893148798169692827871535926011630809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700244775158804797467854162533491454371343441 : Int) * (26462138522024345216521 : Int) * (71304398029539034400909964319679848157893148798169692827871535926011630809 : Int) = (18529974239576084709221451756009481792001861538348907750008798188761 : Int) * 17195344397923308374244534523112346986970861972561 * 4146726950008079368988169 := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogP2 * (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (18529974239576084709221451756009481792001861538348907750008798188761) (71304398029539034400909964319679848157893148798169692827871535926011630809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71304398029539034400909964319679848157893148798169692827871535926011630809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71304398029539034400909964319679848157893148798169692827871535926011630809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18529974239576084709221451756009481792001861538348907750008798188761 : Int) * 71304398029539034400909964319679848157893148798169692827871535926011630809 = (18529974239576084709221451756009481792001861538348907750008798188761 : Int) * 71304398029539034400909964319679848157893148798169692827871535926011630809 := rfl
  have hBridge19 : (q11EdgeS004G015082F01LogP2 * (q11EdgeS004G015082F01LogY ^ 2)) = q11EdgeS004G015082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 2 q11EdgeS004G015082F01LogP2 q11EdgeS004G015082F01LogP3 q11EdgeS004G015082F01LogP2_exact hBridge19
theorem q11EdgeS004G015082F01LogP4_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F01LogP4 := by
  have hBridge1 : q11EdgeS004G015082F01LogP4 = N3.frac (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481) (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721) := rfl
  have hBridge2 : q11EdgeS004G015082F01LogP3 = N3.frac (18529974239576084709221451756009481792001861538348907750008798188761) (71304398029539034400909964319679848157893148798169692827871535926011630809) := rfl
  have hBridge3 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt4 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge8 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge10 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge9.trans hBridge8
  have hInt11 : (71304398029539034400909964319679848157893148798169692827871535926011630809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18529974239576084709221451756009481792001861538348907750008798188761 : Int) * (26462138522024345216521 : Int) * (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 : Int) = (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481 : Int) * 71304398029539034400909964319679848157893148798169692827871535926011630809 * 4146726950008079368988169 := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogP3 * (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481) (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481 : Int) * 295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 = (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481 : Int) * 295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 := rfl
  have hBridge19 : (q11EdgeS004G015082F01LogP3 * (q11EdgeS004G015082F01LogY ^ 2)) = q11EdgeS004G015082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 3 q11EdgeS004G015082F01LogP3 q11EdgeS004G015082F01LogP4 q11EdgeS004G015082F01LogP3_exact hBridge19
theorem q11EdgeS004G015082F01LogP5_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F01LogP5 := by
  have hBridge1 : q11EdgeS004G015082F01LogP5 = N3.frac (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601) (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849) := rfl
  have hBridge2 : q11EdgeS004G015082F01LogP4 = N3.frac (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481) (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721) := rfl
  have hBridge3 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt4 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge8 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge10 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge9.trans hBridge8
  have hInt11 : (295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490342745137205084368815179250962486693728058206808104453318330693754104682802379173720481 : Int) * (26462138522024345216521 : Int) * (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 : Int) = (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601 : Int) * 295679868963192504569390369993696010949761737008995832650712894791827517476627059072057035916898721 * 4146726950008079368988169 := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogP4 * (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601) (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601 : Int) * 1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 = (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601 : Int) * 1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 := rfl
  have hBridge19 : (q11EdgeS004G015082F01LogP4 * (q11EdgeS004G015082F01LogY ^ 2)) = q11EdgeS004G015082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 4 q11EdgeS004G015082F01LogP4 q11EdgeS004G015082F01LogP5 q11EdgeS004G015082F01LogP4_exact hBridge19
theorem q11EdgeS004G015082F01LogP6_exact : (q11EdgeS004G015082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F01LogP6 := by
  have hBridge1 : q11EdgeS004G015082F01LogP6 = N3.frac (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121) (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481) := rfl
  have hBridge2 : q11EdgeS004G015082F01LogP5 = N3.frac (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601) (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849) := rfl
  have hBridge3 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hInt4 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge8 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge10 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge9.trans hBridge8
  have hInt11 : (1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12975517645090400338790150987986970402874109773202842374505692383679139097420083152666994594276507248183077266601 : Int) * (26462138522024345216521 : Int) * (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 : Int) = (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121 : Int) * 1226103681204527823499616283456077339095537231212911159720231100086679734365916189393106410300083858437568321310654220231849 * 4146726950008079368988169 := rfl
  have hBridge15 : (q11EdgeS004G015082F01LogP5 * (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121) (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121 : Int) * 5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 = (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121 : Int) * 5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 := rfl
  have hBridge19 : (q11EdgeS004G015082F01LogP5 * (q11EdgeS004G015082F01LogY ^ 2)) = q11EdgeS004G015082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01LogY ^ 2) 5 q11EdgeS004G015082F01LogP5 q11EdgeS004G015082F01LogP6 q11EdgeS004G015082F01LogP5_exact hBridge19
def q11EdgeS004G015082F01LogPositive : QI := ⟨((359056460007 : Rat) / 137438953472), ((1436225840029 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082F01LogPositive_exact : logPos q11EdgeS004G015082F01LogArgument q11EdgeS004G015082F01LogK = q11EdgeS004G015082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082F01LogArgument q11EdgeS004G015082F01LogK q11EdgeS004G015082F01LogDown q11EdgeS004G015082F01LogUp q11EdgeS004G015082F01LogY q11EdgeS004G015082F01LogH0 q11EdgeS004G015082F01LogP6 q11EdgeS004G015082F01LogPositive
    q11EdgeS004G015082F01LogDown_exact q11EdgeS004G015082F01LogUp_exact q11EdgeS004G015082F01LogY_exact q11EdgeS004G015082F01LogH0_exact q11EdgeS004G015082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F01LogDown = N3.frac (936839753987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082F01LogUp = N3.frac (234209938497) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G015082F01LogY = N3.frac (-162671873789) (2036351381763) := rfl
  have hBridge7 : q11EdgeS004G015082F01LogH0 = N3.frac (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316) (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955) := rfl
  have hBridge8 : q11EdgeS004G015082F01LogP6 = N3.frac (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121) (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (936839753987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 936839753986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2036351381763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036351381762 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-162671873789 : Int) * 1 < (0 : Int) * 2036351381763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162671873788 rfl
  have hBridge16 : q11EdgeS004G015082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082F01LogY) = N3.frac (162671873789) (2036351381763) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-162671873789) (2036351381763))
  have hInt18 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-162671873789 : Int) * (157685966935089833479204398264564341098637625547705102653569445082698924538955053189427506118171631944679162887423573459281316 : Int) * (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) = (-25651071711561360547106164630626901126267525422942926457452737760839566120086931426374333184420241031145009415321140357151580366997826324 : Int) * 2036351381763 * 157349972421247737349117423043529925183927278005656932164096324511123899243625910972115322655177428499487934568200624929753955 := rfl
  have hBridge22 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0) = N3.frac (-25651071711561360547106164630626901126267525422942926457452737760839566120086931426374333184420241031145009415321140357151580366997826324) (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25651071711561360547106164630626901126267525422942926457452737760839566120086931426374333184420241031145009415321140357151580366997826324 : Int) * (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) = (-51302143423122721094212329261253802252535050845885852914905475521679132240173862852748666368840482062290018830642280714303160733995652648 : Int) * 1 * 320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) = N3.frac (-51302143423122721094212329261253802252535050845885852914905475521679132240173862852748666368840482062290018830642280714303160733995652648) (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10353456311464419289111662158126852800323756210202488848340019324838406748149890664339770880459988026491879383985173833468385401338462617399995861899791558050003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162671873789 : Int) * (343359945319353298764042487162272786712953664610312407321434778535697725649063982458550053128015625453765621561325429003625474186715121 : Int) * (10353456311464419289111662158126852800323756210202488848340019324838406748149890664339770880459988026491879383985173833468385401338462617399995861899791558050003 : Int) = (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * 2036351381763 * 5084317178354930131788905869370644545944379145264482014513004888798699922406211987411337205789012961351419386728149762968047964897784023543717994481 := rfl
  have hBridge32 : ((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) = N3.frac (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469) (10353456311464419289111662158126852800323756210202488848340019324838406748149890664339770880459988026491879383985173833468385401338462617399995861899791558050003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2036351381763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-162671873789 : Int) * (-162671873789 : Int) * (4146726950008079368988169 : Int) = (26462138522024345216521 : Int) * 2036351381763 * 2036351381763 := rfl
  have hBridge37 : (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) = N3.frac (26462138522024345216521) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082F01LogY ^ 2) = (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogY) := pow_two q11EdgeS004G015082F01LogY
  have hBridge39 : (q11EdgeS004G015082F01LogY ^ 2) = N3.frac (26462138522024345216521) (4146726950008079368988169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4146726950008079368988169 - (26462138522024345216521 : Int) * 1) * (4146726950008079368988169 : Int) = (4120264811486055023771648 : Int) * 1 * 4146726950008079368988169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2)) = N3.frac (4120264811486055023771648) (4146726950008079368988169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10353456311464419289111662158126852800323756210202488848340019324838406748149890664339770880459988026491879383985173833468385401338462617399995861899791558050003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4146726950008079368988169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10287386228143605293279074975322527616705576241864265342504279380155628518386383960517217578473457212435001860418573805409256099460038488482961521013193206398976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4120264811486055023771648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * 4146726950008079368988169 * (10287386228143605293279074975322527616705576241864265342504279380155628518386383960517217578473457212435001860418573805409256099460038488482961521013193206398976 : Int) = (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * 10353456311464419289111662158126852800323756210202488848340019324838406748149890664339770880459988026491879383985173833468385401338462617399995861899791558050003 * (4120264811486055023771648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))) = N3.frac (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469) (10287386228143605293279074975322527616705576241864265342504279380155628518386383960517217578473457212435001860418573805409256099460038488482961521013193206398976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10287386228143605293279074975322527616705576241864265342504279380155628518386383960517217578473457212435001860418573805409256099460038488482961521013193206398976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * (5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 : Int) = (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * 1 * 10287386228143605293279074975322527616705576241864265342504279380155628518386383960517217578473457212435001860418573805409256099460038488482961521013193206398976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2)))) = N3.frac (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469) (5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G015082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G015082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((234209938497 : Int) * 1099511627776 - (936839753987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G015082F01LogUp - q11EdgeS004G015082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (936839753987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (936839753987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (936839753987 : Int) = (1 : Int) * 1099511627776 * (936839753987 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082F01LogUp - q11EdgeS004G015082F01LogDown) / q11EdgeS004G015082F01LogDown) = N3.frac (1) (936839753987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-51302143423122721094212329261253802252535050845885852914905475521679132240173862852748666368840482062290018830642280714303160733995652648 : Int) * 5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 - (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * 320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665) * (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) = (-317067624450176448177359665274117664645640417818557105935821133292057067650872569805499486172145082963085303068041137310553722560439146427665118838524659215221421 : Int) * 320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 * 5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) = N3.frac (-317067624450176448177359665274117664645640417818557105935821133292057067650872569805499486172145082963085303068041137310553722560439146427665118838524659215221421) (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-317067624450176448177359665274117664645640417818557105935821133292057067650872569805499486172145082963085303068041137310553722560439146427665118838524659215221421 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880) * (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 : Int) = (493388214136497048330866839052618889575103832413148926887794388155402172524132155550262460563321711981273597581147744585198480905351904928597652211075090492005317751850782367459 : Int) * 1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogK : Rat) * L2.lo)) = N3.frac (493388214136497048330866839052618889575103832413148926887794388155402172524132155550262460563321711981273597581147744585198480905351904928597652211075090492005317751850782367459) (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-51302143423122721094212329261253802252535050845885852914905475521679132240173862852748666368840482062290018830642280714303160733995652648 : Int) * 5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 + (55855005689187781115645129163094891522558914700893775791653197848354186657838884260482964166379802483834857045411067310434043160326599583809863469 : Int) * 320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665) * (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) = (-317067624450133439822978990682658617896184834752084735571501445084697494688529337081772950231264511080677190620128584470628756038610112214431667356845125620350291 : Int) * 320419833760377772651412567143229980045330324485726932742897108276456797688850014378336659851855134510861391295902275336304571075864122665 * 5143693114071802646639537487661263808352788120932132671252139690077814259193191980258608789236728606217500930209286902704628049730019244241480760506596603199488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) = N3.frac (-317067624450133439822978990682658617896184834752084735571501445084697494688529337081772950231264511080677190620128584470628756038610112214431667356845125620350291) (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936839753987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-317067624450133439822978990682658617896184834752084735571501445084697494688529337081772950231264511080677190620128584470628756038610112214431667356845125620350291 : Int) * 936839753987 + (1 : Int) * 1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880) * (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) = (-317067624448019607825041460979014754573432460615096944711443949745304775856390555069105303466816635407166902224372300619254738505608257953798870262261971909492051 : Int) * 1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 * 936839753987 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogUp - q11EdgeS004G015082F01LogDown) / q11EdgeS004G015082F01LogDown)) = N3.frac (-317067624448019607825041460979014754573432460615096944711443949745304775856390555069105303466816635407166902224372300619254738505608257953798870262261971909492051) (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-317067624448019607825041460979014754573432460615096944711443949745304775856390555069105303466816635407166902224372300619254738505608257953798870262261971909492051 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880) * (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 : Int) = (493388214136702740656481719775692227716357575101753139409274993972528234546170644878562366022199844153430566497000615406662441122575376599132871000447240621501057724077894066461 : Int) * 1980321848917644018956221932749586566215823426558871078432073780679958489789378912399564383856140513393737858130575457541281799146057409032970092795039692231802880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogUp - q11EdgeS004G015082F01LogDown) / q11EdgeS004G015082F01LogDown)) + ((q11EdgeS004G015082F01LogK : Rat) * L2.hi)) = N3.frac (493388214136702740656481719775692227716357575101753139409274993972528234546170644878562366022199844153430566497000615406662441122575376599132871000447240621501057724077894066461) (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2872451680056 : Int) * 188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 ≤ (493388214136497048330866839052618889575103832413148926887794388155402172524132155550262460563321711981273597581147744585198480905351904928597652211075090492005317751850782367459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25088551276598446549564436811542749418353792286173243865709713823079758815529604370894872179932888073182878953678380373933130466680703496171446347015197257562557503964062941184 rfl
  have hInt115 : (493388214136497048330866839052618889575103832413148926887794388155402172524132155550262460563321711981273597581147744585198480905351904928597652211075090492005317751850782367459 : Int) * 1099511627776 < ((2872451680056 : Int)+1) * 188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163769657276491078573671450024469763381464573436375343783833455263372581290421601111546494383496039672039008456540378928328393652320437959762133364425813430437442496035937058815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogK : Rat) * L2.lo))) = N3.frac (2872451680056) 1099511627776 := root129_rdn_cert (2872451680056 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2872451680058 : Int)-1) * 188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 < (493388214136702740656481719775692227716357575101753139409274993972528234546170644878562366022199844153430566497000615406662441122575376599132871000447240621501057724077894066461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62391446481357445340778451091499077618011821467406923819057576780900805792612312686456841035287517979584959773952798830357493971679950279110744558484433490623173632626037620735 rfl
  have hInt119 : (493388214136702740656481719775692227716357575101753139409274993972528234546170644878562366022199844153430566497000615406662441122575376599132871000447240621501057724077894066461 : Int) * 1099511627776 ≤ (2872451680058 : Int) * 188858208553089525123235886836012512799818365722548587649543169086452340105951205482441366563428927745221887410218759302261524119001141455933579711441010688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126466762071732079782457435744513435181806544255141663830485592305551534313338892795984525528141409765636927636265960471904030147321191176822835152956577197376826367373962379264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogUp - q11EdgeS004G015082F01LogDown) / q11EdgeS004G015082F01LogDown)) + ((q11EdgeS004G015082F01LogK : Rat) * L2.hi))) = N3.frac (2872451680058) 1099511627776 := root129_rup_cert (2872451680058 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082F01LogPositive.lo = N3.frac (359056460007) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G015082F01LogPositive.hi = N3.frac (1436225840029) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2872451680056 : Int) * 137438953472 = (359056460007 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogK : Rat) * L2.lo))) = q11EdgeS004G015082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2872451680058 : Int) * 549755813888 = (1436225840029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082F01LogY * q11EdgeS004G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F01LogY) * q11EdgeS004G015082F01LogP6) / ((1 : Rat) - (q11EdgeS004G015082F01LogY ^ 2))))) + ((q11EdgeS004G015082F01LogUp - q11EdgeS004G015082F01LogDown) / q11EdgeS004G015082F01LogDown)) + ((q11EdgeS004G015082F01LogK : Rat) * L2.hi))) = q11EdgeS004G015082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082F01LogValue : QI := ⟨((359056460007 : Rat) / 137438953472), ((1436225840029 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082F01LogValue_exact : logI q11EdgeS004G015082F01LogArgument = q11EdgeS004G015082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082F01LogArgument q11EdgeS004G015082F01LogK q11EdgeS004G015082F01LogPositive q11EdgeS004G015082F01LogValue q11EdgeS004G015082F01LogK_exact q11EdgeS004G015082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F01LogArgument = N3.frac (411779970015751100831603165226564215401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (411779970015751100831603165226564215401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411779970015751100831603165226564215400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F01LogPositive.lo = N3.frac (359056460007) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G015082F01LogPositive.hi = N3.frac (1436225840029) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G015082F01LogValue.lo = N3.frac (359056460007) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G015082F01LogValue.hi = N3.frac (1436225840029) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (359056460007 : Int) * 137438953472 = (359056460007 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G015082F01LogPositive.lo = q11EdgeS004G015082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1436225840029 : Int) * 549755813888 = (1436225840029 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G015082F01LogPositive.hi = q11EdgeS004G015082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082F01AtanMagnitude : Rat := ((19901782246373693549 : Rat) / 3962200579687500000)
def q11EdgeS004G015082F01AtanReduced : Rat := ((3962200579687500000 : Rat) / 19901782246373693549)
def q11EdgeS004G015082F01AtanRatio : Rat := ((-4052979927623693549 : Rat) / 83569329565182274196)
def q11EdgeS004G015082F01AtanDown : Rat := ((-833196405 : Rat) / 17179869184)
def q11EdgeS004G015082F01AtanUp : Rat := ((-53324569919 : Rat) / 1099511627776)
def q11EdgeS004G015082F01AtanIndex : Nat := 1
theorem q11EdgeS004G015082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082F01AtanArgument = q11EdgeS004G015082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082F01AtanArgument = N3.frac (19901782246373693549) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (19901782246373693549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19901782246373693549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082F01AtanMagnitude = N3.frac (19901782246373693549) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19901782246373693549 : Int) * 3962200579687500000 = (19901782246373693549 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082F01AtanArgument = q11EdgeS004G015082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082F01AtanMagnitude = q11EdgeS004G015082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G015082F01AtanMagnitude = N3.frac (19901782246373693549) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (19901782246373693549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15939581666686193548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (19901782246373693549 : Int) = (3962200579687500000 : Int) * 1 * (19901782246373693549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082F01AtanMagnitude) = N3.frac (3962200579687500000) (19901782246373693549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082F01AtanReduced = N3.frac (3962200579687500000) (19901782246373693549) := rfl
  have hInt14 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 19901782246373693549 = (3962200579687500000 : Int) * 19901782246373693549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082F01AtanMagnitude) = q11EdgeS004G015082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082F01AtanIndex_exact : atIdx q11EdgeS004G015082F01AtanReduced = q11EdgeS004G015082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G015082F01AtanReduced = N3.frac (3962200579687500000) (19901782246373693549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19901782246373693549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19901782246373693548 rfl
  have hInt12 : (1 : Int) * 19901782246373693549 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11795822391126306451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19901782246373693549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19901782246373693548 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3962200579687500000 : Int) * 8 < (3 : Int) * 19901782246373693549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28007742101621080646 rfl
  have hBridge25 : q11EdgeS004G015082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G015082F01AtanIndex]
theorem q11EdgeS004G015082F01AtanRatio_exact : (q11EdgeS004G015082F01AtanReduced - (q11EdgeS004G015082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082F01AtanReduced * ((q11EdgeS004G015082F01AtanIndex : Rat) / 4)) = q11EdgeS004G015082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G015082F01AtanReduced = N3.frac (3962200579687500000) (19901782246373693549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G015082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G015082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79607128985494774196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 4 - (1 : Int) * 19901782246373693549) * (79607128985494774196 : Int) = (-4052979927623693549 : Int) * 19901782246373693549 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082F01AtanReduced - ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4052979927623693549) (79607128985494774196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (1 : Int) * (19901782246373693549 : Int) = (990550144921875000 : Int) * 19901782246373693549 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082F01AtanReduced * ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (990550144921875000) (19901782246373693549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19901782246373693549 + (990550144921875000 : Int) * 1) * (19901782246373693549 : Int) = (20892332391295568549 : Int) * 1 * 19901782246373693549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082F01AtanReduced * ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20892332391295568549) (19901782246373693549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79607128985494774196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19901782246373693549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83569329565182274196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20892332391295568549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4052979927623693549 : Int) * 19901782246373693549 * (83569329565182274196 : Int) = (-4052979927623693549 : Int) * 79607128985494774196 * (20892332391295568549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F01AtanReduced - ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F01AtanReduced * ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4052979927623693549) (83569329565182274196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082F01AtanRatio = N3.frac (-4052979927623693549) (83569329565182274196) := rfl
  have hInt35 : (83569329565182274196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (83569329565182274196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4052979927623693549 : Int) * 83569329565182274196 = (-4052979927623693549 : Int) * 83569329565182274196 := rfl
  have hBridge38 : ((q11EdgeS004G015082F01AtanReduced - ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F01AtanReduced * ((q11EdgeS004G015082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082F01AtanDown_exact : rdn q11EdgeS004G015082F01AtanRatio = q11EdgeS004G015082F01AtanDown := by
  have hBridge1 : q11EdgeS004G015082F01AtanRatio = N3.frac (-4052979927623693549) (83569329565182274196) := rfl
  have hInt2 : 0 < (83569329565182274196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-53324569920 : Int) * 83569329565182274196 ≤ (-4052979927623693549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1103416262833367296 rfl
  have hInt4 : (-4052979927623693549 : Int) * 1099511627776 < ((-53324569920 : Int)+1) * 83569329565182274196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82465913302348906899 rfl
  have hBridge5 : (rdn q11EdgeS004G015082F01AtanRatio) = N3.frac (-53324569920) 1099511627776 := root129_rdn_cert (-53324569920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53324569920 : Int) * 17179869184 = (-833196405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082F01AtanRatio) = q11EdgeS004G015082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082F01AtanUp_exact : rup q11EdgeS004G015082F01AtanRatio = q11EdgeS004G015082F01AtanUp := by
  have hBridge1 : q11EdgeS004G015082F01AtanRatio = N3.frac (-4052979927623693549) (83569329565182274196) := rfl
  have hInt2 : 0 < (83569329565182274196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-53324569919 : Int)-1) * 83569329565182274196 < (-4052979927623693549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103416262833367295 rfl
  have hInt4 : (-4052979927623693549 : Int) * 1099511627776 ≤ (-53324569919 : Int) * 83569329565182274196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82465913302348906900 rfl
  have hBridge5 : (rup q11EdgeS004G015082F01AtanRatio) = N3.frac (-53324569919) 1099511627776 := root129_rup_cert (-53324569919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F01AtanUp = N3.frac (-53324569919) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53324569919 : Int) * 1099511627776 = (-53324569919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082F01AtanRatio) = q11EdgeS004G015082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082F01AtanH0 : Rat := ((172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777 : Rat) / (77 * 2 ^ 340))
def q11EdgeS004G015082F01AtanH1 : Rat := ((583495136833314595068029026027559512542104133175356862849844668061370664242439752437 : Rat) / (231 * 2 ^ 272))
def q11EdgeS004G015082F01AtanH2 : Rat := ((1976427631591110748493846831126558948118041673732430554007616357 : Rat) / (385 * 2 ^ 204))
def q11EdgeS004G015082F01AtanH3 : Rat := ((956485515655797883062986217224988278813271 : Rat) / (77 * 2 ^ 136))
def q11EdgeS004G015082F01AtanH4 : Rat := ((3240379010729136768191 : Rat) / (99 * 2 ^ 68))
def q11EdgeS004G015082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F01AtanP1 : Rat := ((694216249304924025 : Rat) / (1 * 2 ^ 68))
def q11EdgeS004G015082F01AtanP2 : Rat := ((481936200798996426823943111022200625 : Rat) / (1 * 2 ^ 136))
def q11EdgeS004G015082F01AtanP3 : Rat := ((334567941722944028534958976350997373396866903932515625 : Rat) / (1 * 2 ^ 204))
def q11EdgeS004G015082F01AtanP4 : Rat := ((232262501640570604152613713961863648247251262260874925057781617750390625 : Rat) / (1 * 2 ^ 272))
def q11EdgeS004G015082F01AtanP5 : Rat := ((161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625 : Rat) / (1 * 2 ^ 340))
def q11EdgeS004G015082F01AtanP6 : Rat := ((111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS004G015082F01AtanH6_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 6 0 = q11EdgeS004G015082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082F01AtanH5_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 5 1 = q11EdgeS004G015082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-694216249304924025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH6)) = q11EdgeS004G015082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F01AtanDown ^ 2) 5 0 q11EdgeS004G015082F01AtanH6 q11EdgeS004G015082F01AtanH5 q11EdgeS004G015082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_341f87d5882f2aef : q11EdgeS004G015082F01AtanH4 = N3.frac (3240379010729136768191) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanH4_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 4 2 = q11EdgeS004G015082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH4 = N3.frac (3240379010729136768191) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_341f87d5882f2aef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-694216249304924025 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-694216249304924025 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH5) = N3.frac (-694216249304924025) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-694216249304924025 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3240379010729136768191 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH5)) = N3.frac (3240379010729136768191) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3240379010729136768191 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3240379010729136768191 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH5)) = q11EdgeS004G015082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F01AtanDown ^ 2) 4 1 q11EdgeS004G015082F01AtanH5 q11EdgeS004G015082F01AtanH4 q11EdgeS004G015082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e12708899f1c2609 : q11EdgeS004G015082F01AtanH3 = N3.frac (956485515655797883062986217224988278813271) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanH3_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 3 3 = q11EdgeS004G015082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH3 = N3.frac (956485515655797883062986217224988278813271) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_e12708899f1c2609
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F01AtanH4 = N3.frac (3240379010729136768191) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_341f87d5882f2aef
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-694216249304924025 : Int) * (3240379010729136768191 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-249947084794975721410953900410143520975 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH4) = N3.frac (-249947084794975721410953900410143520975) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-249947084794975721410953900410143520975 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (956485515655797883062986217224988278813271 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH4)) = N3.frac (956485515655797883062986217224988278813271) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (956485515655797883062986217224988278813271 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (956485515655797883062986217224988278813271 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH4)) = q11EdgeS004G015082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F01AtanDown ^ 2) 3 2 q11EdgeS004G015082F01AtanH4 q11EdgeS004G015082F01AtanH3 q11EdgeS004G015082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92d282429d573a8b : q11EdgeS004G015082F01AtanH2 = N3.frac (1976427631591110748493846831126558948118041673732430554007616357) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanH2_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 2 4 = q11EdgeS004G015082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH2 = N3.frac (1976427631591110748493846831126558948118041673732430554007616357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_92d282429d573a8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F01AtanH3 = N3.frac (956485515655797883062986217224988278813271) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_e12708899f1c2609
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-694216249304924025 : Int) * (956485515655797883062986217224988278813271 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-664007787193054194770093327550675637862482921594043816735775 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH3) = N3.frac (-664007787193054194770093327550675637862482921594043816735775) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-664007787193054194770093327550675637862482921594043816735775 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1976427631591110748493846831126558948118041673732430554007616357 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH3)) = N3.frac (1976427631591110748493846831126558948118041673732430554007616357) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1976427631591110748493846831126558948118041673732430554007616357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1976427631591110748493846831126558948118041673732430554007616357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH3)) = q11EdgeS004G015082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F01AtanDown ^ 2) 2 3 q11EdgeS004G015082F01AtanH3 q11EdgeS004G015082F01AtanH2 q11EdgeS004G015082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_169cda3e4e6a30bc : q11EdgeS004G015082F01AtanH1 = N3.frac (583495136833314595068029026027559512542104133175356862849844668061370664242439752437) (((231 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanH1_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 1 5 = q11EdgeS004G015082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH1 = N3.frac (583495136833314595068029026027559512542104133175356862849844668061370664242439752437) (((231 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_169cda3e4e6a30bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F01AtanH2 = N3.frac (1976427631591110748493846831126558948118041673732430554007616357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_92d282429d573a8b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-694216249304924025 : Int) * (1976427631591110748493846831126558948118041673732430554007616357 : Int) * (((77 * 2 ^ 272 : Nat) : Int) : Int) = (-274413635485159014821791878067344532144099627764825842225677768469713430646455385 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH2) = N3.frac (-274413635485159014821791878067344532144099627764825842225677768469713430646455385) (((77 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 272 : Nat) : Int) + (-274413635485159014821791878067344532144099627764825842225677768469713430646455385 : Int) * 3) * (((231 * 2 ^ 272 : Nat) : Int) : Int) = (583495136833314595068029026027559512542104133175356862849844668061370664242439752437 : Int) * 3 * ((77 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH2)) = N3.frac (583495136833314595068029026027559512542104133175356862849844668061370664242439752437) (((231 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (583495136833314595068029026027559512542104133175356862849844668061370664242439752437 : Int) * ((231 * 2 ^ 272 : Nat) : Int) = (583495136833314595068029026027559512542104133175356862849844668061370664242439752437 : Int) * ((231 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH2)) = q11EdgeS004G015082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F01AtanDown ^ 2) 1 4 q11EdgeS004G015082F01AtanH2 q11EdgeS004G015082F01AtanH1 q11EdgeS004G015082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78dc243995068bd9 : q11EdgeS004G015082F01AtanH0 = N3.frac (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777) (((77 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanH0_exact : hsum (-q11EdgeS004G015082F01AtanDown ^ 2) 0 6 = q11EdgeS004G015082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge8 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (-694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F01AtanH0 = N3.frac (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777) (((77 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_78dc243995068bd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F01AtanH1 = N3.frac (583495136833314595068029026027559512542104133175356862849844668061370664242439752437) (((231 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_169cda3e4e6a30bc
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-694216249304924025 : Int) * (583495136833314595068029026027559512542104133175356862849844668061370664242439752437 : Int) * (((77 * 2 ^ 340 : Nat) : Int) : Int) = (-135023935126695694038740350230454764951467064463923024940330820375254150379695680501010351315364532975 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((231 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH1) = N3.frac (-135023935126695694038740350230454764951467064463923024940330820375254150379695680501010351315364532975) (((77 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 340 : Nat) : Int) + (-135023935126695694038740350230454764951467064463923024940330820375254150379695680501010351315364532975 : Int) * 1) * (((77 * 2 ^ 340 : Nat) : Int) : Int) = (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777 : Int) * 1 * ((77 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH1)) = N3.frac (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777) (((77 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777 : Int) * ((77 * 2 ^ 340 : Nat) : Int) = (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777 : Int) * ((77 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F01AtanDown ^ 2)) * q11EdgeS004G015082F01AtanH1)) = q11EdgeS004G015082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F01AtanDown ^ 2) 0 5 q11EdgeS004G015082F01AtanH1 q11EdgeS004G015082F01AtanH0 q11EdgeS004G015082F01AtanH1_exact hBridge33
theorem q11EdgeS004G015082F01AtanP0_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e5ea67f65c408c4 : q11EdgeS004G015082F01AtanP1 = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanP1_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP1 = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_8e5ea67f65c408c4
  have hBridge2 : q11EdgeS004G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge10 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (694216249304924025 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01AtanP0 * (q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (694216249304924025 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (694216249304924025 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F01AtanP0 * (q11EdgeS004G015082F01AtanDown ^ 2)) = q11EdgeS004G015082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01AtanDown ^ 2) 0 q11EdgeS004G015082F01AtanP0 q11EdgeS004G015082F01AtanP1 q11EdgeS004G015082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf24f95163e6a400 : q11EdgeS004G015082F01AtanP2 = N3.frac (481936200798996426823943111022200625) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanP2_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP2 = N3.frac (481936200798996426823943111022200625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_cf24f95163e6a400
  have hBridge2 : q11EdgeS004G015082F01AtanP1 = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_8e5ea67f65c408c4
  have hBridge3 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge10 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (694216249304924025 : Int) * (694216249304924025 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (481936200798996426823943111022200625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01AtanP1 * (q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (481936200798996426823943111022200625) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481936200798996426823943111022200625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (481936200798996426823943111022200625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F01AtanP1 * (q11EdgeS004G015082F01AtanDown ^ 2)) = q11EdgeS004G015082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01AtanDown ^ 2) 1 q11EdgeS004G015082F01AtanP1 q11EdgeS004G015082F01AtanP2 q11EdgeS004G015082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d865b233fbe044c : q11EdgeS004G015082F01AtanP3 = N3.frac (334567941722944028534958976350997373396866903932515625) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanP3_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP3 = N3.frac (334567941722944028534958976350997373396866903932515625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_4d865b233fbe044c
  have hBridge2 : q11EdgeS004G015082F01AtanP2 = N3.frac (481936200798996426823943111022200625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_cf24f95163e6a400
  have hBridge3 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge10 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481936200798996426823943111022200625 : Int) * (694216249304924025 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (334567941722944028534958976350997373396866903932515625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01AtanP2 * (q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (334567941722944028534958976350997373396866903932515625) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334567941722944028534958976350997373396866903932515625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (334567941722944028534958976350997373396866903932515625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F01AtanP2 * (q11EdgeS004G015082F01AtanDown ^ 2)) = q11EdgeS004G015082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01AtanDown ^ 2) 2 q11EdgeS004G015082F01AtanP2 q11EdgeS004G015082F01AtanP3 q11EdgeS004G015082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d0e64fc9e11f9af : q11EdgeS004G015082F01AtanP4 = N3.frac (232262501640570604152613713961863648247251262260874925057781617750390625) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanP4_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP4 = N3.frac (232262501640570604152613713961863648247251262260874925057781617750390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_5d0e64fc9e11f9af
  have hBridge2 : q11EdgeS004G015082F01AtanP3 = N3.frac (334567941722944028534958976350997373396866903932515625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_4d865b233fbe044c
  have hBridge3 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge10 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334567941722944028534958976350997373396866903932515625 : Int) * (694216249304924025 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (232262501640570604152613713961863648247251262260874925057781617750390625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01AtanP3 * (q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (232262501640570604152613713961863648247251262260874925057781617750390625) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232262501640570604152613713961863648247251262260874925057781617750390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (232262501640570604152613713961863648247251262260874925057781617750390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F01AtanP3 * (q11EdgeS004G015082F01AtanDown ^ 2)) = q11EdgeS004G015082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01AtanDown ^ 2) 3 q11EdgeS004G015082F01AtanP3 q11EdgeS004G015082F01AtanP4 q11EdgeS004G015082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8858196da24198cc : q11EdgeS004G015082F01AtanP5 = N3.frac (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanP5_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP5 = N3.frac (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8858196da24198cc
  have hBridge2 : q11EdgeS004G015082F01AtanP4 = N3.frac (232262501640570604152613713961863648247251262260874925057781617750390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_5d0e64fc9e11f9af
  have hBridge3 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge10 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232262501640570604152613713961863648247251262260874925057781617750390625 : Int) * (694216249304924025 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01AtanP4 * (q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F01AtanP4 * (q11EdgeS004G015082F01AtanDown ^ 2)) = q11EdgeS004G015082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01AtanDown ^ 2) 4 q11EdgeS004G015082F01AtanP4 q11EdgeS004G015082F01AtanP5 q11EdgeS004G015082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed6305121afac8c9 : q11EdgeS004G015082F01AtanP6 = N3.frac (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanP6_exact : (q11EdgeS004G015082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G015082F01AtanP6 = N3.frac (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_ed6305121afac8c9
  have hBridge2 : q11EdgeS004G015082F01AtanP5 = N3.frac (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8858196da24198cc
  have hBridge3 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-833196405 : Int) * (-833196405 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (694216249304924025 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F01AtanDown ^ 2) = (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanDown) := pow_two q11EdgeS004G015082F01AtanDown
  have hBridge10 : (q11EdgeS004G015082F01AtanDown ^ 2) = N3.frac (694216249304924025) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161240402743095687891303207967460598867112355971995900006685845106020126427726179697265625 : Int) * (694216249304924025 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F01AtanP5 * (q11EdgeS004G015082F01AtanDown ^ 2)) = N3.frac (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F01AtanP5 * (q11EdgeS004G015082F01AtanDown ^ 2)) = q11EdgeS004G015082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F01AtanDown ^ 2) 5 q11EdgeS004G015082F01AtanP5 q11EdgeS004G015082F01AtanP6 q11EdgeS004G015082F01AtanP5_exact hBridge19
def q11EdgeS004G015082F01AtanSeries : QI := ⟨((-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305 : Rat) / (1001 * 2 ^ 442)), ((-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551 : Rat) / (1001 * 2 ^ 442))⟩
def q11EdgeS004G015082F01AtanShifted : QI := ⟨((1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019 : Rat) / (477313995361328125 * 2 ^ 442)), ((1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS004G015082F01AtanPositive : QI := ⟨((7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387 : Rat) / (477313995361328125 * 2 ^ 442)), ((7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS004G015082F01AtanValue : QI := ⟨((377758689541 : Rat) / 274877906944), ((755517379083 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a20c091813410431 : q11EdgeS004G015082F01AtanSeries.lo = N3.frac (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305) (((1001 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a0ddfdfc36914c7 : q11EdgeS004G015082F01AtanSeries.hi = N3.frac (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551) (((1001 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanSeries_exact : atser q11EdgeS004G015082F01AtanRatio = q11EdgeS004G015082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082F01AtanRatio q11EdgeS004G015082F01AtanDown q11EdgeS004G015082F01AtanUp q11EdgeS004G015082F01AtanH0 q11EdgeS004G015082F01AtanP6 q11EdgeS004G015082F01AtanSeries
    q11EdgeS004G015082F01AtanDown_exact q11EdgeS004G015082F01AtanUp_exact q11EdgeS004G015082F01AtanH0_exact q11EdgeS004G015082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F01AtanDown = N3.frac (-833196405) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G015082F01AtanUp = N3.frac (-53324569919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082F01AtanH0 = N3.frac (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777) (((77 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_78dc243995068bd9
  have hBridge7 : q11EdgeS004G015082F01AtanP6 = N3.frac (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_ed6305121afac8c9
  have hInt8 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-833196405 : Int) * 1 < (0 : Int) * 17179869184 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833196404 rfl
  have hBridge11 : q11EdgeS004G015082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-833196405 : Int) * (172325321212564228518884315253539754650415236222604091162358829953836719930492697113826556630598383381777 : Int) * (((77 * 2 ^ 374 : Nat) : Int) : Int) = (-143580838124778756033532886080135987099308006577899508494769648437543071003078365113994162778143486032508338911685 : Int) * 17179869184 * ((77 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanH0) = N3.frac (-143580838124778756033532886080135987099308006577899508494769648437543071003078365113994162778143486032508338911685) (((77 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082F01AtanDown) = N3.frac (833196405) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-833196405) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (833196405 : Int) * (111935707628727271693021010868797347669670544059902082456234299424432474287416046749886836055304140869140625 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) = N3.frac (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) / (13 : Rat)) = N3.frac (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-143580838124778756033532886080135987099308006577899508494769648437543071003078365113994162778143486032508338911685 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125 : Int) * ((77 * 2 ^ 374 : Nat) : Int)) * (((1001 * 2 ^ 442 : Nat) : Int) : Int) = (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305 : Int) * ((77 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanH0) - (((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) / (13 : Rat))) = N3.frac (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305) (((1001 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-143580838124778756033532886080135987099308006577899508494769648437543071003078365113994162778143486032508338911685 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (93264429187386637500083369845347876751904624845104519754547988118130706741529986891317645958103791353781544189453125 : Int) * ((77 * 2 ^ 374 : Nat) : Int)) * (((1001 * 2 ^ 442 : Nat) : Int) : Int) = (-550908586753514690165957994330591224867198038108996929393579104037303043459216742868290848499513344012667552422387640795884586202965055 : Int) * ((77 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanH0) + (((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) / (13 : Rat))) = N3.frac (-550908586753514690165957994330591224867198038108996929393579104037303043459216742868290848499513344012667552422387640795884586202965055) (((1001 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-53324569919 : Int) * 17179869184 - (-833196405 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge44 : (q11EdgeS004G015082F01AtanUp - q11EdgeS004G015082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-550908586753514690165957994330591224867198038108996929393579104037303043459216742868290848499513344012667552422387640795884586202965055 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 442 : Nat) : Int)) * (((1001 * 2 ^ 442 : Nat) : Int) : Int) = (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanH0) + (((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F01AtanUp - q11EdgeS004G015082F01AtanDown)) = N3.frac (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551) (((1001 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082F01AtanSeries.lo = N3.frac (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a20c091813410431
  have hBridge53 : q11EdgeS004G015082F01AtanSeries.hi = N3.frac (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9a0ddfdfc36914c7
  have hInt54 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) = (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanH0) - (((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) / (13 : Rat))) = q11EdgeS004G015082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) = (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082F01AtanDown * q11EdgeS004G015082F01AtanH0) + (((-q11EdgeS004G015082F01AtanDown) * q11EdgeS004G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F01AtanUp - q11EdgeS004G015082F01AtanDown)) = q11EdgeS004G015082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f0e5a8635d03a097 : q11EdgeS004G015082F01AtanShifted.lo = N3.frac (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_489d06b9f0c7deb2 : q11EdgeS004G015082F01AtanShifted.hi = N3.frac (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanShifted_exact : atanS q11EdgeS004G015082F01AtanReduced = q11EdgeS004G015082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082F01AtanReduced q11EdgeS004G015082F01AtanRatio q11EdgeS004G015082F01AtanIndex q11EdgeS004G015082F01AtanSeries q11EdgeS004G015082F01AtanShifted
    q11EdgeS004G015082F01AtanIndex_exact q11EdgeS004G015082F01AtanRatio_exact q11EdgeS004G015082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082F01AtanSeries.lo = N3.frac (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a20c091813410431
  have hBridge9 : q11EdgeS004G015082F01AtanSeries.hi = N3.frac (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551) (((1001 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9a0ddfdfc36914c7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) + (-550908586753514704528680089188133399880036994292569949186891330183399085659606913060419686695131325275585029970371509278242391378746305 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G015082F01AtanSeries.lo) = N3.frac (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 442 : Nat) : Int) + (-550908586743175361654098012337608924502497978564180787399090893091929083395627989789735416356216244018133880545318284495305705239487551 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G015082F01AtanSeries.hi) = N3.frac (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082F01AtanShifted.lo = N3.frac (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f0e5a8635d03a097
  have hBridge21 : q11EdgeS004G015082F01AtanShifted.hi = N3.frac (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_489d06b9f0c7deb2
  have hInt22 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G015082F01AtanSeries.lo) = q11EdgeS004G015082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G015082F01AtanSeries.hi) = q11EdgeS004G015082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3acd715dff007b49 : q11EdgeS004G015082F01AtanPositive.lo = N3.frac (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6001e2c6afe353ce : q11EdgeS004G015082F01AtanPositive.hi = N3.frac (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F01AtanPositive_exact : atanP q11EdgeS004G015082F01AtanMagnitude = q11EdgeS004G015082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082F01AtanMagnitude q11EdgeS004G015082F01AtanReduced q11EdgeS004G015082F01AtanShifted q11EdgeS004G015082F01AtanPositive
    q11EdgeS004G015082F01AtanReduced_exact q11EdgeS004G015082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F01AtanMagnitude = N3.frac (19901782246373693549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (19901782246373693549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15939581666686193548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082F01AtanShifted.lo = N3.frac (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f0e5a8635d03a097
  have hBridge24 : q11EdgeS004G015082F01AtanShifted.hi = N3.frac (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_489d06b9f0c7deb2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (1065283189819728753164178083602602860888574785443529020748989048784731684059269949993118465659892373146839079076979756538827260776036571132064091995573 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F01AtanShifted.hi) = N3.frac (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (1065283189814798570279333064884409602401571911501208290716997909894717908072999384691316954338723325769014980857016138585462750827184619590886638355019 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F01AtanShifted.lo) = N3.frac (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082F01AtanPositive.lo = N3.frac (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3acd715dff007b49
  have hBridge46 : q11EdgeS004G015082F01AtanPositive.hi = N3.frac (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6001e2c6afe353ce
  have hInt47 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F01AtanShifted.hi) = q11EdgeS004G015082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F01AtanShifted.lo) = q11EdgeS004G015082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082F01AtanValue_exact : atanI q11EdgeS004G015082F01AtanArgument = q11EdgeS004G015082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082F01AtanArgument q11EdgeS004G015082F01AtanMagnitude q11EdgeS004G015082F01AtanPositive q11EdgeS004G015082F01AtanValue
    q11EdgeS004G015082F01AtanMagnitude_exact q11EdgeS004G015082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F01AtanArgument = N3.frac (19901782246373693549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (19901782246373693549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19901782246373693549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F01AtanPositive.lo = N3.frac (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3acd715dff007b49
  have hBridge10 : q11EdgeS004G015082F01AtanPositive.hi = N3.frac (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6001e2c6afe353ce
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1511034758164 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) ≤ (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1238023875743037156802220669644497219266941967556306550923720098086011843824032394904197296676756116791261470082337092040187803253409406021387851661312 rfl
  have hInt13 : (7449667338132314319487663598542478837717232417333870509427764825467749626609505980588814799453241270793989612545713614937487758454632885543270649037387 : Int) * 1099511627776 < ((1511034758164 : Int)+1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4182761991083009082334483623963367599365623486449928589204502675732808330225638012640752665257313644293677206035563250539505813898590593978612148338687 rfl
  have hBridge14 : (rdn q11EdgeS004G015082F01AtanPositive.lo) = N3.frac (1511034758164) 1099511627776 := root129_rdn_cert (1511034758164 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1511034758166 : Int)-1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) < (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1238031447667398471286581335967892742809335118945572370048942286874729149311270631720622662781551297210815870380628457068905238381438210008457964158975 rfl
  have hInt17 : (7449667338137244502399612546594802327399918812744230563552918791627794578296417659759710411644658670209538460575347581696276961784074338797346570763701 : Int) * 1099511627776 ≤ (1511034758166 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4182754419158647767850122957639972075823230335060662770079280486944091024738399775824327299152518463874122805737271885510788378770561789991542035841024 rfl
  have hBridge18 : (rup q11EdgeS004G015082F01AtanPositive.hi) = N3.frac (1511034758166) 1099511627776 := root129_rup_cert (1511034758166 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082F01AtanValue.lo = N3.frac (377758689541) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G015082F01AtanValue.hi = N3.frac (755517379083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1511034758164 : Int) * 274877906944 = (377758689541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082F01AtanPositive.lo) = q11EdgeS004G015082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1511034758166 : Int) * 549755813888 = (755517379083 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082F01AtanPositive.hi) = q11EdgeS004G015082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082F01 : EV := ⟨⟨((2308667362663 : Rat) / 1099511627776), ((2308667362669 : Rat) / 1099511627776)⟩, ⟨((359056460007 : Rat) / 274877906944), ((1436225840029 : Rat) / 1099511627776)⟩, ⟨((377758689541 : Rat) / 274877906944), ((755517379083 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G015082F01AtU_exact : edge q11EdgeS004G015082F01U q11EdgeS004G015082Y = q11EdgeS004G015082F01 := by
  refine q11Edge082_exact q11EdgeS004G015082F01U q11EdgeS004G015082Y q11EdgeS004G015082F01LogArgument q11EdgeS004G015082F01AtanArgument q11EdgeS004G015082F01LogValue q11EdgeS004G015082F01AtanValue q11EdgeS004G015082F01
    q11EdgeS004G015082F01LogArgument_exact q11EdgeS004G015082F01AtanArgument_exact q11EdgeS004G015082F01LogValue_exact q11EdgeS004G015082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F01U = N3.frac (19901782246373693549) (5495913327066005000) := rfl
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
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (19901782246373693549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19901782246373693549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082F01LogValue.lo = N3.frac (359056460007) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G015082F01LogValue.hi = N3.frac (1436225840029) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (359056460007 : Int) * (274877906944 : Int) = (359056460007 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) = N3.frac (359056460007) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1436225840029 : Int) * (1099511627776 : Int) = (1436225840029 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) = N3.frac (1436225840029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082F01AtanValue.lo = N3.frac (377758689541) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G015082F01AtanValue.hi = N3.frac (755517379083) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((359056460007 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (84178553063 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) - (1 : Rat)) = N3.frac (84178553063) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19901782246373693549 : Int) * (84178553063 : Int) * (1510705152089538758935838720000 : Int) = (1675303232874639301741797290587 : Int) * 5495913327066005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) - (1 : Rat))) = N3.frac (1675303232874639301741797290587) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (75535257604476937946791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (377758689541 : Int) * (75535257604476937946791936 : Int) = (74837784934067027164921875 : Int) * 1099182665413201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.lo) = N3.frac (74837784934067027164921875) (75535257604476937946791936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (75535257604476937946791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1675303232874639301741797290587 : Int) * 75535257604476937946791936 + (74837784934067027164921875 : Int) * 1510705152089538758935838720000) * (1510705152089538758935838720000 : Int) = (3172058931555979845040234790587 : Int) * 1510705152089538758935838720000 * 75535257604476937946791936 := rfl
  have hBridge57 : ((q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.lo)) = N3.frac (3172058931555979845040234790587) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1436225840029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (336714212253 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) - (1 : Rat)) = N3.frac (336714212253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19901782246373693549 : Int) * (336714212253 : Int) * (6042820608358155035743354880000 : Int) = (6701212931518458989213562855897 : Int) * 5495913327066005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) - (1 : Rat))) = N3.frac (6701212931518458989213562855897) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (755517379083 : Int) * (151070515208953875893583872 : Int) = (149675569868332164358828125 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.hi) = N3.frac (149675569868332164358828125) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6701212931518458989213562855897 : Int) * 151070515208953875893583872 + (149675569868332164358828125 : Int) * 6042820608358155035743354880000) * (6042820608358155035743354880000 : Int) = (12688235726251745563566687855897 : Int) * 6042820608358155035743354880000 * 151070515208953875893583872 := rfl
  have hBridge77 : ((q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.hi)) = N3.frac (12688235726251745563566687855897) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1510705152089538758935838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2308667362663 : Int) * 1510705152089538758935838720000 ≤ (3172058931555979845040234790587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553021662315892677221141184512 rfl
  have hInt80 : (3172058931555979845040234790587 : Int) * 1099511627776 < ((2308667362663 : Int)+1) * 1510705152089538758935838720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957683489773646081714697535487 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.lo))) = N3.frac (2308667362663) 1099511627776 := root129_rdn_cert (2308667362663 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6042820608358155035743354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2308667362669 : Int)-1) * 6042820608358155035743354880000 < (12688235726251745563566687855897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2593195818721061050214170755071 rfl
  have hInt84 : (12688235726251745563566687855897 : Int) * 1099511627776 ≤ (2308667362669 : Int) * 6042820608358155035743354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3449624789637093985529184124928 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.hi))) = N3.frac (2308667362669) 1099511627776 := root129_rup_cert (2308667362669 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082F01.g.lo = N3.frac (2308667362663) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2308667362663 : Int) * 1099511627776 = (2308667362663 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.lo))) = q11EdgeS004G015082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082F01.g.hi = N3.frac (2308667362669) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2308667362669 : Int) * 1099511627776 = (2308667362669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F01AtanValue.hi))) = q11EdgeS004G015082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082F01.l.lo = N3.frac (359056460007) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (359056460007 : Int) * 274877906944 = (359056460007 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.lo) = q11EdgeS004G015082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082F01.l.hi = N3.frac (1436225840029) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1436225840029 : Int) * 1099511627776 = (1436225840029 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F01LogValue.hi) = q11EdgeS004G015082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082F01.a.lo = N3.frac (377758689541) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (377758689541 : Int) * 274877906944 = (377758689541 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G015082F01AtanValue.lo = q11EdgeS004G015082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082F01.a.hi = N3.frac (755517379083) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (755517379083 : Int) * 549755813888 = (755517379083 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G015082F01AtanValue.hi = q11EdgeS004G015082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082F01_exact : edge (q11EdgeS004G015082X + frequencyEdge 1) q11EdgeS004G015082Y = q11EdgeS004G015082F01 := by
  rw [q11EdgeS004G015082F01U_exact]
  exact q11EdgeS004G015082F01AtU_exact

end Li2Lean.P0.Q11Data
end
