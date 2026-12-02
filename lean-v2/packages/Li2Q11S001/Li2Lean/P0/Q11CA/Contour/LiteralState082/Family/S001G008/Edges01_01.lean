/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G008.Coordinates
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
def q11EdgeS001G008082P01U : Rat := ((1269170358751829198087 : Rat) / 625865653557065502500)
def q11EdgeS001G008082P01LogArgument : Rat := ((1613630633170876330584764803388141484459569 : Rat) / 391707816302412738282193239075577506250000)
def q11EdgeS001G008082P01AtanArgument : Rat := ((1269170358751829198087 : Rat) / 53265689112500000000)
theorem q11EdgeS001G008082P01U_exact : q11EdgeS001G008082X - pinnedEdge 1 = q11EdgeS001G008082P01U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (12 : Int) * 1251731307114131005000) * (625865653557065502500 : Int) = (1269170358751829198087 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 1) = N3.frac (1269170358751829198087) (625865653557065502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P01U = N3.frac (1269170358751829198087) (625865653557065502500) := rfl
  have hInt9 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269170358751829198087 : Int) * 625865653557065502500 = (1269170358751829198087 : Int) * 625865653557065502500 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 1) = q11EdgeS001G008082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P01LogArgument_exact : q11EdgeS001G008082P01U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P01LogArgument := by
  have hBridge1 : q11EdgeS001G008082P01U = N3.frac (1269170358751829198087) (625865653557065502500) := rfl
  have hInt2 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269170358751829198087 : Int) * (1269170358751829198087 : Int) * (391707816302412738282193239075577506250000 : Int) = (1610793399534246829547108553388141484459569 : Int) * 625865653557065502500 * 625865653557065502500 := rfl
  have hBridge6 : (q11EdgeS001G008082P01U * q11EdgeS001G008082P01U) = N3.frac (1610793399534246829547108553388141484459569) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01U ^ 2) = (q11EdgeS001G008082P01U * q11EdgeS001G008082P01U) := pow_two q11EdgeS001G008082P01U
  have hBridge8 : (q11EdgeS001G008082P01U ^ 2) = N3.frac (1610793399534246829547108553388141484459569) (391707816302412738282193239075577506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1610793399534246829547108553388141484459569 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 391707816302412738282193239075577506250000) * (391707816302412738282193239075577506250000 : Int) = (1613630633170876330584764803388141484459569 : Int) * 391707816302412738282193239075577506250000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P01U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (1613630633170876330584764803388141484459569) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P01LogArgument = N3.frac (1613630633170876330584764803388141484459569) (391707816302412738282193239075577506250000) := rfl
  have hInt23 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1613630633170876330584764803388141484459569 : Int) * 391707816302412738282193239075577506250000 = (1613630633170876330584764803388141484459569 : Int) * 391707816302412738282193239075577506250000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P01U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P01AtanArgument_exact : q11EdgeS001G008082P01U / q11EdgeS001G008082Y = q11EdgeS001G008082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P01U = N3.frac (1269170358751829198087) (625865653557065502500) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269170358751829198087 : Int) * 250346261422826201 * (53265689112500000000 : Int) = (1269170358751829198087 : Int) * 625865653557065502500 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P01U / q11EdgeS001G008082Y) = N3.frac (1269170358751829198087) (53265689112500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P01AtanArgument = N3.frac (1269170358751829198087) (53265689112500000000) := rfl
  have hInt10 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269170358751829198087 : Int) * 53265689112500000000 = (1269170358751829198087 : Int) * 53265689112500000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P01U / q11EdgeS001G008082Y) = q11EdgeS001G008082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P01LogK : Int := 2
def q11EdgeS001G008082P01LogDown : Rat := ((1132352719467 : Rat) / 1099511627776)
def q11EdgeS001G008082P01LogUp : Rat := ((283088179867 : Rat) / 274877906944)
def q11EdgeS001G008082P01LogY : Rat := ((32841091691 : Rat) / 2231864347243)
theorem q11EdgeS001G008082P01LogK_exact : logRed q11EdgeS001G008082P01LogArgument = q11EdgeS001G008082P01LogK := by
  have hBridge1 : q11EdgeS001G008082P01LogArgument = N3.frac (1613630633170876330584764803388141484459569) (391707816302412738282193239075577506250000) := rfl
  have hInt2 : (391707816302412738282193239075577506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (114465294533017482719203150728192457002529 : Int) * 1613630633170876330584764803388141484459569 + (-471536941583021850766512351127444509394837 : Int) * 391707816302412738282193239075577506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P01LogArgument.num = (1613630633170876330584764803388141484459569 : Int) ∧ q11EdgeS001G008082P01LogArgument.den = (391707816302412738282193239075577506250000 : Nat) := N3.canonical hInt2 (114465294533017482719203150728192457002529) (-471536941583021850766512351127444509394837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1613630633170876330584764803388141484459569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1613630633170876330584764803388141484459569 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1613630633170876330584764803388141484459569 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391707816302412738282193239075577506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391707816302412738282193239075577506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391707816302412738282193239075577506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1613630633170876330584764803388141484459569 : Int) * 1 * (1566831265209650953128772956302310025000000 : Int) = (1613630633170876330584764803388141484459569 : Int) * 391707816302412738282193239075577506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P01LogArgument / pow2z (2 : Int)) = N3.frac (1613630633170876330584764803388141484459569) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1613630633170876330584764803388141484459569 : Int) * 3 ≤ (4 : Int) * 1566831265209650953128772956302310025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1426433161325974820760797415044815646621293 rfl
  have hBridge42 : (q11EdgeS001G008082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt45 : (2 : Int) * 1566831265209650953128772956302310025000000 ≤ (1613630633170876330584764803388141484459569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1707229369093327085496748497559804403378707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1613630633170876330584764803388141484459569 : Int) - (Nat.log2 391707816302412738282193239075577506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G008082P01LogDown_exact : rdn (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK) = q11EdgeS001G008082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogArgument = N3.frac (1613630633170876330584764803388141484459569) (391707816302412738282193239075577506250000) := rfl
  have hInt10 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613630633170876330584764803388141484459569 : Int) * 1 * (1566831265209650953128772956302310025000000 : Int) = (1613630633170876330584764803388141484459569 : Int) * 391707816302412738282193239075577506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK) = N3.frac (1613630633170876330584764803388141484459569) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1566831265209650953128772956302310025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132352719467 : Int) * 1566831265209650953128772956302310025000000 ≤ (1613630633170876330584764803388141484459569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 859211928430033605682130130646962174388544 rfl
  have hInt18 : (1613630633170876330584764803388141484459569 : Int) * 1099511627776 < ((1132352719467 : Int)+1) * 1566831265209650953128772956302310025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707619336779617347446642825655347850611455 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK)) = N3.frac (1132352719467) 1099511627776 := root129_rdn_cert (1132352719467 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P01LogDown = N3.frac (1132352719467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132352719467 : Int) * 1099511627776 = (1132352719467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK)) = q11EdgeS001G008082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P01LogUp_exact : rup (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK) = q11EdgeS001G008082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogArgument = N3.frac (1613630633170876330584764803388141484459569) (391707816302412738282193239075577506250000) := rfl
  have hInt10 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613630633170876330584764803388141484459569 : Int) * 1 * (1566831265209650953128772956302310025000000 : Int) = (1613630633170876330584764803388141484459569 : Int) * 391707816302412738282193239075577506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK) = N3.frac (1613630633170876330584764803388141484459569) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1566831265209650953128772956302310025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132352719468 : Int)-1) * 1566831265209650953128772956302310025000000 < (1613630633170876330584764803388141484459569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859211928430033605682130130646962174388543 rfl
  have hInt18 : (1613630633170876330584764803388141484459569 : Int) * 1099511627776 ≤ (1132352719468 : Int) * 1566831265209650953128772956302310025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707619336779617347446642825655347850611456 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK)) = N3.frac (1132352719468) 1099511627776 := root129_rup_cert (1132352719468 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P01LogUp = N3.frac (283088179867) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132352719468 : Int) * 274877906944 = (283088179867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P01LogArgument / pow2z q11EdgeS001G008082P01LogK)) = q11EdgeS001G008082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P01LogY_exact : logCoordinate q11EdgeS001G008082P01LogDown = q11EdgeS001G008082P01LogY := by
  have hBridge1 : q11EdgeS001G008082P01LogDown = N3.frac (1132352719467) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1132352719467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32841091691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P01LogDown - (1 : Rat)) = N3.frac (32841091691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1132352719467 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231864347243 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P01LogDown + (1 : Rat)) = N3.frac (2231864347243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32841091691 : Int) * 1099511627776 * (2231864347243 : Int) = (32841091691 : Int) * 1099511627776 * (2231864347243 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P01LogDown - (1 : Rat)) / (q11EdgeS001G008082P01LogDown + (1 : Rat))) = N3.frac (32841091691) (2231864347243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P01LogDown = ((q11EdgeS001G008082P01LogDown - (1 : Rat)) / (q11EdgeS001G008082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P01LogDown = N3.frac (32841091691) (2231864347243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt23 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32841091691 : Int) * 2231864347243 = (32841091691 : Int) * 2231864347243 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P01LogDown = q11EdgeS001G008082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P01LogH0 : Rat := ((10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892 : Rat) / 10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785)
def q11EdgeS001G008082P01LogH1 : Rat := ((711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547 : Rat) / 2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465)
def q11EdgeS001G008082P01LogH2 : Rat := ((85665740944928916297546159963694634094868298028024663497584890017891165288032 : Rat) / 428262459481769030482834169181442807307984380672370796049182607149205592548785)
def q11EdgeS001G008082P01LogH3 : Rat := ((2456854952099946155849015067698504484137989002248255 : Rat) / 17195088411976979255581637164213785020346829136377893)
def q11EdgeS001G008082P01LogH4 : Rat := ((54803109945169757321866868 : Rat) / 493140627984947825688403851)
def q11EdgeS001G008082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P01LogP1 : Rat := ((1078537303456669239481 : Rat) / 4981218464494422481701049)
def q11EdgeS001G008082P01LogP2 : Rat := ((1163242714947583429034344513774154929149361 : Rat) / 24812537391020172085976388404348896133256607700401)
def q11EdgeS001G008082P01LogP3 : Rat := ((1254600661045181583885120421574735651723495957601489126127121641 : Rat) / 123596669403107945305291246517010911199995492257538469278263378686639420649)
def q11EdgeS001G008082P01LogP4 : Rat := ((1353133613878624836360588977807803350940443266319098216733422469938638149723046708321 : Rat) / 615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801)
def q11EdgeS001G008082P01LogP5 : Rat := ((1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401 : Rat) / 3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249)
def q11EdgeS001G008082P01LogP6 : Rat := ((1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881 : Rat) / 15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201)
theorem q11EdgeS001G008082P01LogH6_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 6 0 = q11EdgeS001G008082P01LogH6 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P01LogH5_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 5 1 = q11EdgeS001G008082P01LogH5 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1078537303456669239481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4981218464494422481701049 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH6)) = q11EdgeS001G008082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 5 0 q11EdgeS001G008082P01LogH6 q11EdgeS001G008082P01LogH5 q11EdgeS001G008082P01LogH6_exact hBridge32
theorem q11EdgeS001G008082P01LogH4_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 4 2 = q11EdgeS001G008082P01LogH4 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH4 = N3.frac (54803109945169757321866868) (493140627984947825688403851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54793403109438647298711539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1078537303456669239481 : Int) * (1 : Int) * (54793403109438647298711539 : Int) = (1078537303456669239481 : Int) * 4981218464494422481701049 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH5) = N3.frac (1078537303456669239481) (54793403109438647298711539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54793403109438647298711539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493140627984947825688403851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54793403109438647298711539 + (1078537303456669239481 : Int) * 9) * (493140627984947825688403851 : Int) = (54803109945169757321866868 : Int) * 9 * 54793403109438647298711539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH5)) = N3.frac (54803109945169757321866868) (493140627984947825688403851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493140627984947825688403851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493140627984947825688403851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54803109945169757321866868 : Int) * 493140627984947825688403851 = (54803109945169757321866868 : Int) * 493140627984947825688403851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH5)) = q11EdgeS001G008082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 4 1 q11EdgeS001G008082P01LogH5 q11EdgeS001G008082P01LogH4 q11EdgeS001G008082P01LogH5_exact hBridge32
theorem q11EdgeS001G008082P01LogH3_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 3 3 = q11EdgeS001G008082P01LogH3 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH3 = N3.frac (2456854952099946155849015067698504484137989002248255) (17195088411976979255581637164213785020346829136377893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P01LogH4 = N3.frac (54803109945169757321866868) (493140627984947825688403851) := rfl
  have hInt19 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493140627984947825688403851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2456441201710997036511662452030540717192404162339699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1078537303456669239481 : Int) * (54803109945169757321866868 : Int) * (2456441201710997036511662452030540717192404162339699 : Int) = (59107198421302762478945095423395277940691415508 : Int) * 4981218464494422481701049 * 493140627984947825688403851 := rfl
  have hBridge23 : ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH4) = N3.frac (59107198421302762478945095423395277940691415508) (2456441201710997036511662452030540717192404162339699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2456441201710997036511662452030540717192404162339699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17195088411976979255581637164213785020346829136377893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2456441201710997036511662452030540717192404162339699 + (59107198421302762478945095423395277940691415508 : Int) * 7) * (17195088411976979255581637164213785020346829136377893 : Int) = (2456854952099946155849015067698504484137989002248255 : Int) * 7 * 2456441201710997036511662452030540717192404162339699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH4)) = N3.frac (2456854952099946155849015067698504484137989002248255) (17195088411976979255581637164213785020346829136377893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17195088411976979255581637164213785020346829136377893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17195088411976979255581637164213785020346829136377893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2456854952099946155849015067698504484137989002248255 : Int) * 17195088411976979255581637164213785020346829136377893 = (2456854952099946155849015067698504484137989002248255 : Int) * 17195088411976979255581637164213785020346829136377893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH4)) = q11EdgeS001G008082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 3 2 q11EdgeS001G008082P01LogH4 q11EdgeS001G008082P01LogH3 q11EdgeS001G008082P01LogH4_exact hBridge32
theorem q11EdgeS001G008082P01LogH2_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 2 4 = q11EdgeS001G008082P01LogH2 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH2 = N3.frac (85665740944928916297546159963694634094868298028024663497584890017891165288032) (428262459481769030482834169181442807307984380672370796049182607149205592548785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P01LogH3 = N3.frac (2456854952099946155849015067698504484137989002248255) (17195088411976979255581637164213785020346829136377893) := rfl
  have hInt19 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17195088411976979255581637164213785020346829136377893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85652491896353806096566833836288561461596876134474159209836521429841118509757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1078537303456669239481 : Int) * (2456854952099946155849015067698504484137989002248255 : Int) * (85652491896353806096566833836288561461596876134474159209836521429841118509757 : Int) = (2649809715022040195865225481214526654284378710100857549673717610009355655 : Int) * 4981218464494422481701049 * 17195088411976979255581637164213785020346829136377893 := rfl
  have hBridge23 : ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH3) = N3.frac (2649809715022040195865225481214526654284378710100857549673717610009355655) (85652491896353806096566833836288561461596876134474159209836521429841118509757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85652491896353806096566833836288561461596876134474159209836521429841118509757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428262459481769030482834169181442807307984380672370796049182607149205592548785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85652491896353806096566833836288561461596876134474159209836521429841118509757 + (2649809715022040195865225481214526654284378710100857549673717610009355655 : Int) * 5) * (428262459481769030482834169181442807307984380672370796049182607149205592548785 : Int) = (85665740944928916297546159963694634094868298028024663497584890017891165288032 : Int) * 5 * 85652491896353806096566833836288561461596876134474159209836521429841118509757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH3)) = N3.frac (85665740944928916297546159963694634094868298028024663497584890017891165288032) (428262459481769030482834169181442807307984380672370796049182607149205592548785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428262459481769030482834169181442807307984380672370796049182607149205592548785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428262459481769030482834169181442807307984380672370796049182607149205592548785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85665740944928916297546159963694634094868298028024663497584890017891165288032 : Int) * 428262459481769030482834169181442807307984380672370796049182607149205592548785 = (85665740944928916297546159963694634094868298028024663497584890017891165288032 : Int) * 428262459481769030482834169181442807307984380672370796049182607149205592548785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH3)) = q11EdgeS001G008082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 2 3 q11EdgeS001G008082P01LogH3 q11EdgeS001G008082P01LogH2 q11EdgeS001G008082P01LogH3_exact hBridge32
theorem q11EdgeS001G008082P01LogH1_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 1 5 = q11EdgeS001G008082P01LogH1 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH1 = N3.frac (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547) (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P01LogH2 = N3.frac (85665740944928916297546159963694634094868298028024663497584890017891165288032) (428262459481769030482834169181442807307984380672370796049182607149205592548785) := rfl
  have hInt19 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428262459481769030482834169181442807307984380672370796049182607149205592548785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1078537303456669239481 : Int) * (85665740944928916297546159963694634094868298028024663497584890017891165288032 : Int) * (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) = (92393697237361213677165231394455699749363499418370017451482629397600992361988638393210439751191392 : Int) * 4981218464494422481701049 * 428262459481769030482834169181442807307984380672370796049182607149205592548785 := rfl
  have hBridge23 : ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH2) = N3.frac (92393697237361213677165231394455699749363499418370017451482629397600992361988638393210439751191392) (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 + (92393697237361213677165231394455699749363499418370017451482629397600992361988638393210439751191392 : Int) * 3) * (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) = (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547 : Int) * 3 * 2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH2)) = N3.frac (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547) (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547 : Int) * 2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 = (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547 : Int) * 2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH2)) = q11EdgeS001G008082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 1 4 q11EdgeS001G008082P01LogH2 q11EdgeS001G008082P01LogH1 q11EdgeS001G008082P01LogH2_exact hBridge32
theorem q11EdgeS001G008082P01LogH0_exact : hsum (q11EdgeS001G008082P01LogY ^ 2) 0 6 = q11EdgeS001G008082P01LogH0 := by
  have hBridge1 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt2 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge6 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge8 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P01LogH0 = N3.frac (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892) (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P01LogH1 = N3.frac (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547) (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465) := rfl
  have hInt19 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1078537303456669239481 : Int) * (711182017304031479233958360516136079970332375182124373736219420649346946787132204162602818668523916547 : Int) * (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) = (767036335209964393614889393742430304638320082211268838677239223983441898031157779950568057578886887606420218743378001592107 : Int) * 4981218464494422481701049 * 2133268870820382354060843585854224872811749035048118011156303814059848037384310646572628824686318175465 := rfl
  have hBridge23 : ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH1) = N3.frac (767036335209964393614889393742430304638320082211268838677239223983441898031157779950568057578886887606420218743378001592107) (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 + (767036335209964393614889393742430304638320082211268838677239223983441898031157779950568057578886887606420218743378001592107 : Int) * 1) * (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) = (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892 : Int) * 1 * 10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH1)) = N3.frac (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892) (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892 : Int) * 10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 = (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892 : Int) * 10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P01LogY ^ 2) * q11EdgeS001G008082P01LogH1)) = q11EdgeS001G008082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 0 5 q11EdgeS001G008082P01LogH1 q11EdgeS001G008082P01LogH0 q11EdgeS001G008082P01LogH1_exact hBridge32
theorem q11EdgeS001G008082P01LogP0_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P01LogP0 := by
  have hBridge1 : q11EdgeS001G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P01LogP1_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P01LogP1 := by
  have hBridge1 : q11EdgeS001G008082P01LogP1 = N3.frac (1078537303456669239481) (4981218464494422481701049) := rfl
  have hBridge2 : q11EdgeS001G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt4 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge8 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge10 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1078537303456669239481 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 1 * 4981218464494422481701049 := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogP0 * (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1078537303456669239481 : Int) * 4981218464494422481701049 = (1078537303456669239481 : Int) * 4981218464494422481701049 := rfl
  have hBridge19 : (q11EdgeS001G008082P01LogP0 * (q11EdgeS001G008082P01LogY ^ 2)) = q11EdgeS001G008082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 0 q11EdgeS001G008082P01LogP0 q11EdgeS001G008082P01LogP1 q11EdgeS001G008082P01LogP0_exact hBridge19
theorem q11EdgeS001G008082P01LogP2_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P01LogP2 := by
  have hBridge1 : q11EdgeS001G008082P01LogP2 = N3.frac (1163242714947583429034344513774154929149361) (24812537391020172085976388404348896133256607700401) := rfl
  have hBridge2 : q11EdgeS001G008082P01LogP1 = N3.frac (1078537303456669239481) (4981218464494422481701049) := rfl
  have hBridge3 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt4 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge8 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge10 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge9.trans hBridge8
  have hInt11 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24812537391020172085976388404348896133256607700401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1078537303456669239481 : Int) * (1078537303456669239481 : Int) * (24812537391020172085976388404348896133256607700401 : Int) = (1163242714947583429034344513774154929149361 : Int) * 4981218464494422481701049 * 4981218464494422481701049 := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogP1 * (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (1163242714947583429034344513774154929149361) (24812537391020172085976388404348896133256607700401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24812537391020172085976388404348896133256607700401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24812537391020172085976388404348896133256607700401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1163242714947583429034344513774154929149361 : Int) * 24812537391020172085976388404348896133256607700401 = (1163242714947583429034344513774154929149361 : Int) * 24812537391020172085976388404348896133256607700401 := rfl
  have hBridge19 : (q11EdgeS001G008082P01LogP1 * (q11EdgeS001G008082P01LogY ^ 2)) = q11EdgeS001G008082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 1 q11EdgeS001G008082P01LogP1 q11EdgeS001G008082P01LogP2 q11EdgeS001G008082P01LogP1_exact hBridge19
theorem q11EdgeS001G008082P01LogP3_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P01LogP3 := by
  have hBridge1 : q11EdgeS001G008082P01LogP3 = N3.frac (1254600661045181583885120421574735651723495957601489126127121641) (123596669403107945305291246517010911199995492257538469278263378686639420649) := rfl
  have hBridge2 : q11EdgeS001G008082P01LogP2 = N3.frac (1163242714947583429034344513774154929149361) (24812537391020172085976388404348896133256607700401) := rfl
  have hBridge3 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt4 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge8 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge10 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge9.trans hBridge8
  have hInt11 : (24812537391020172085976388404348896133256607700401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123596669403107945305291246517010911199995492257538469278263378686639420649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1163242714947583429034344513774154929149361 : Int) * (1078537303456669239481 : Int) * (123596669403107945305291246517010911199995492257538469278263378686639420649 : Int) = (1254600661045181583885120421574735651723495957601489126127121641 : Int) * 24812537391020172085976388404348896133256607700401 * 4981218464494422481701049 := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogP2 * (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (1254600661045181583885120421574735651723495957601489126127121641) (123596669403107945305291246517010911199995492257538469278263378686639420649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123596669403107945305291246517010911199995492257538469278263378686639420649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123596669403107945305291246517010911199995492257538469278263378686639420649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1254600661045181583885120421574735651723495957601489126127121641 : Int) * 123596669403107945305291246517010911199995492257538469278263378686639420649 = (1254600661045181583885120421574735651723495957601489126127121641 : Int) * 123596669403107945305291246517010911199995492257538469278263378686639420649 := rfl
  have hBridge19 : (q11EdgeS001G008082P01LogP2 * (q11EdgeS001G008082P01LogY ^ 2)) = q11EdgeS001G008082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 2 q11EdgeS001G008082P01LogP2 q11EdgeS001G008082P01LogP3 q11EdgeS001G008082P01LogP2_exact hBridge19
theorem q11EdgeS001G008082P01LogP4_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P01LogP4 := by
  have hBridge1 : q11EdgeS001G008082P01LogP4 = N3.frac (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321) (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801) := rfl
  have hBridge2 : q11EdgeS001G008082P01LogP3 = N3.frac (1254600661045181583885120421574735651723495957601489126127121641) (123596669403107945305291246517010911199995492257538469278263378686639420649) := rfl
  have hBridge3 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt4 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge8 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge10 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge9.trans hBridge8
  have hInt11 : (123596669403107945305291246517010911199995492257538469278263378686639420649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1254600661045181583885120421574735651723495957601489126127121641 : Int) * (1078537303456669239481 : Int) * (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 : Int) = (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321 : Int) * 123596669403107945305291246517010911199995492257538469278263378686639420649 * 4981218464494422481701049 := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogP3 * (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321) (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321 : Int) * 615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 = (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321 : Int) * 615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 := rfl
  have hBridge19 : (q11EdgeS001G008082P01LogP3 * (q11EdgeS001G008082P01LogY ^ 2)) = q11EdgeS001G008082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 3 q11EdgeS001G008082P01LogP3 q11EdgeS001G008082P01LogP4 q11EdgeS001G008082P01LogP3_exact hBridge19
theorem q11EdgeS001G008082P01LogP5_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P01LogP5 := by
  have hBridge1 : q11EdgeS001G008082P01LogP5 = N3.frac (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401) (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249) := rfl
  have hBridge2 : q11EdgeS001G008082P01LogP4 = N3.frac (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321) (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801) := rfl
  have hBridge3 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt4 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge8 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge10 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge9.trans hBridge8
  have hInt11 : (615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1353133613878624836360588977807803350940443266319098216733422469938638149723046708321 : Int) * (1078537303456669239481 : Int) * (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 : Int) = (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401 : Int) * 615662011780774128156087614965144263437734209249096107115816396554068697657809710410571089375560801 * 4981218464494422481701049 := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogP4 * (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401) (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401 : Int) * 3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 = (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401 : Int) * 3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 := rfl
  have hBridge19 : (q11EdgeS001G008082P01LogP4 * (q11EdgeS001G008082P01LogY ^ 2)) = q11EdgeS001G008082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 4 q11EdgeS001G008082P01LogP4 q11EdgeS001G008082P01LogP5 q11EdgeS001G008082P01LogP4_exact hBridge19
theorem q11EdgeS001G008082P01LogP6_exact : (q11EdgeS001G008082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P01LogP6 := by
  have hBridge1 : q11EdgeS001G008082P01LogP6 = N3.frac (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881) (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201) := rfl
  have hBridge2 : q11EdgeS001G008082P01LogP5 = N3.frac (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401) (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249) := rfl
  have hBridge3 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hInt4 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge8 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge10 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge9.trans hBridge8
  have hInt11 : (3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1459405079129229898723294682279263322854388936941486500622745065588612712956359462306435749330191504421401 : Int) * (1078537303456669239481 : Int) * (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 : Int) = (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881 : Int) * 3066746980970174747138316711906544037073858179071538661570097794896586245019693748423876203653533618605387627632414804980249 * 4981218464494422481701049 := rfl
  have hBridge15 : (q11EdgeS001G008082P01LogP5 * (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881) (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881 : Int) * 15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 = (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881 : Int) * 15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 := rfl
  have hBridge19 : (q11EdgeS001G008082P01LogP5 * (q11EdgeS001G008082P01LogY ^ 2)) = q11EdgeS001G008082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01LogY ^ 2) 5 q11EdgeS001G008082P01LogP5 q11EdgeS001G008082P01LogP6 q11EdgeS001G008082P01LogP5_exact hBridge19
def q11EdgeS001G008082P01LogPositive : QI := ⟨((389151737985 : Rat) / 274877906944), ((778303475971 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082P01LogPositive_exact : logPos q11EdgeS001G008082P01LogArgument q11EdgeS001G008082P01LogK = q11EdgeS001G008082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P01LogArgument q11EdgeS001G008082P01LogK q11EdgeS001G008082P01LogDown q11EdgeS001G008082P01LogUp q11EdgeS001G008082P01LogY q11EdgeS001G008082P01LogH0 q11EdgeS001G008082P01LogP6 q11EdgeS001G008082P01LogPositive
    q11EdgeS001G008082P01LogDown_exact q11EdgeS001G008082P01LogUp_exact q11EdgeS001G008082P01LogY_exact q11EdgeS001G008082P01LogH0_exact q11EdgeS001G008082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01LogDown = N3.frac (1132352719467) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P01LogUp = N3.frac (283088179867) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G008082P01LogY = N3.frac (32841091691) (2231864347243) := rfl
  have hBridge7 : q11EdgeS001G008082P01LogH0 = N3.frac (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892) (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785) := rfl
  have hBridge8 : q11EdgeS001G008082P01LogP6 = N3.frac (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881) (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1132352719467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132352719466 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231864347243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231864347242 rfl
  have hInt15 : (0 : Int) * 2231864347243 ≤ (32841091691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32841091691 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G008082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32841091691 : Int) * (10627045325396865463227882296149917518765556910565092731179066098540654780891269996068681613717072875355274549965060677258154892 : Int) * (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) = (349003769935771389641858071315615057515866867632546897008569324281923284950427712642328782409568233631671585695881318548213623285652202372 : Int) * 2231864347243 * 10626278289061655498834267406756175088460918590482881462340388859316671338993238838288731045659493988467668129746317299256562785 := rfl
  have hBridge21 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0) = N3.frac (349003769935771389641858071315615057515866867632546897008569324281923284950427712642328782409568233631671585695881318548213623285652202372) (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (349003769935771389641858071315615057515866867632546897008569324281923284950427712642328782409568233631671585695881318548213623285652202372 : Int) * (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) = (698007539871542779283716142631230115031733735265093794017138648563846569900855425284657564819136467263343171391762637096427246571304404744 : Int) * 1 * 23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) = N3.frac (698007539871542779283716142631230115031733735265093794017138648563846569900855425284657564819136467263343171391762637096427246571304404744) (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34094264836533894726740610988907347528386573682523242535573865351345824254097167492466908799863003465935289633778336571440844444842090310432401833561370662978843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32841091691 : Int) * (1574022818695006611016639433466892192473313615066758681128611989933517484936362322414142203419306901470579319497711443610532881 : Int) * (34094264836533894726740610988907347528386573682523242535573865351345824254097167492466908799863003465935289633778336571440844444842090310432401833561370662978843 : Int) = (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * 2231864347243 * 15276136687541159736832387856974480035072568428819750489688101990345390588580981341981950811529939914727942125462630832084986548981078633194367581201 := rfl
  have hBridge31 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) = N3.frac (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771) (34094264836533894726740610988907347528386573682523242535573865351345824254097167492466908799863003465935289633778336571440844444842090310432401833561370662978843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231864347243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32841091691 : Int) * (32841091691 : Int) * (4981218464494422481701049 : Int) = (1078537303456669239481 : Int) * 2231864347243 * 2231864347243 := rfl
  have hBridge36 : (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) = N3.frac (1078537303456669239481) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G008082P01LogY ^ 2) = (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogY) := pow_two q11EdgeS001G008082P01LogY
  have hBridge38 : (q11EdgeS001G008082P01LogY ^ 2) = N3.frac (1078537303456669239481) (4981218464494422481701049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4981218464494422481701049 - (1078537303456669239481 : Int) * 1) * (4981218464494422481701049 : Int) = (4980139927190965812461568 : Int) * 1 * 4981218464494422481701049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2)) = N3.frac (4980139927190965812461568) (4981218464494422481701049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34094264836533894726740610988907347528386573682523242535573865351345824254097167492466908799863003465935289633778336571440844444842090310432401833561370662978843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4981218464494422481701049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34086882719744149582132386935777913875942007843048539591092014740977467312843871702705487054859724273842923632365970244293645398667294421393773679704171899518976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4980139927190965812461568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * 4981218464494422481701049 * (34086882719744149582132386935777913875942007843048539591092014740977467312843871702705487054859724273842923632365970244293645398667294421393773679704171899518976 : Int) = (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * 34094264836533894726740610988907347528386573682523242535573865351345824254097167492466908799863003465935289633778336571440844444842090310432401833561370662978843 * (4980139927190965812461568 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))) = N3.frac (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771) (34086882719744149582132386935777913875942007843048539591092014740977467312843871702705487054859724273842923632365970244293645398667294421393773679704171899518976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34086882719744149582132386935777913875942007843048539591092014740977467312843871702705487054859724273842923632365970244293645398667294421393773679704171899518976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * (17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 : Int) = (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * 1 * 34086882719744149582132386935777913875942007843048539591092014740977467312843871702705487054859724273842923632365970244293645398667294421393773679704171899518976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2)))) = N3.frac (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771) (17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G008082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G008082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G008082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G008082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283088179867 : Int) * 1099511627776 - (1132352719467 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G008082P01LogUp - q11EdgeS001G008082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132352719467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132352719467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1132352719467 : Int) = (1 : Int) * 1099511627776 * (1132352719467 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G008082P01LogUp - q11EdgeS001G008082P01LogDown) / q11EdgeS001G008082P01LogDown) = N3.frac (1) (1132352719467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((698007539871542779283716142631230115031733735265093794017138648563846569900855425284657564819136467263343171391762637096427246571304404744 : Int) * 17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 - (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * 23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755) * (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) = (579362536465768370525815746607374712243164768673959777968969910922911685907043382320650599320768602166008654506245564034423248743073152278000115220586847378650927 : Int) * 23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 * 17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) = N3.frac (579362536465768370525815746607374712243164768673959777968969910922911685907043382320650599320768602166008654506245564034423248743073152278000115220586847378650927) (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G008082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((579362536465768370525815746607374712243164768673959777968969910922911685907043382320650599320768602166008654506245564034423248743073152278000115220586847378650927 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640) * (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 : Int) = (2657776767604876862460613148963971153059066355492115871587421729746920055064024472570407939998800946813771507702347107864093057482446883384394090225343401927369367857835392522751 : Int) * 19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogK : Rat) * L2.lo)) = N3.frac (2657776767604876862460613148963971153059066355492115871587421729746920055064024472570407939998800946813771507702347107864093057482446883384394090225343401927369367857835392522751) (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((698007539871542779283716142631230115031733735265093794017138648563846569900855425284657564819136467263343171391762637096427246571304404744 : Int) * 17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 + (51692627712488981076248626361172500505828112503006100933114977724968616716946786330400548577606231670864398170512725584273486438291391771 : Int) * 23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755) * (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) = (579362536465768370525935156577390561789450903000854086445138373862793630000198877919195276825384749242431879773459834429582945502847036674099786974259300493641937 : Int) * 23716411657239054616886683773219981081867245851464239867112077268573592037029711772607674350383615379017074700206619090288407189327871151755 * 17043441359872074791066193467888956937971003921524269795546007370488733656421935851352743527429862136921461816182985122146822699333647210696886839852085949759488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) = N3.frac (579362536465768370525935156577390561789450903000854086445138373862793630000198877919195276825384749242431879773459834429582945502847036674099786974259300493641937) (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132352719467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((579362536465768370525935156577390561789450903000854086445138373862793630000198877919195276825384749242431879773459834429582945502847036674099786974259300493641937 : Int) * 1132352719467 + (1 : Int) * 19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640) * (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) = (579362536483152684116772899721238858944672014358355273780925993522355572670730903326049870198168732171245221317075148428597590142508771942126579391213255139739857 : Int) * 19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 * 1132352719467 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogUp - q11EdgeS001G008082P01LogDown) / q11EdgeS001G008082P01LogDown)) = N3.frac (579362536483152684116772899721238858944672014358355273780925993522355572670730903326049870198168732171245221317075148428597590142508771942126579391213255139739857) (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G008082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((579362536483152684116772899721238858944672014358355273780925993522355572670730903326049870198168732171245221317075148428597590142508771942126579391213255139739857 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640) * (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 : Int) = (2657776767606534759802372592500268821465445116077444830703276861054346979768709569123373890547329122341521656891265466278787168180652670594504337322939297009633194094565807728129 : Int) * 19685174770652246383681453455411745263356509529360531613855638512914487373167335908312418774181490768144288397691347816079580217730362528354904300029159271972208640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogUp - q11EdgeS001G008082P01LogDown) / q11EdgeS001G008082P01LogDown)) + ((q11EdgeS001G008082P01LogK : Rat) * L2.hi)) = N3.frac (2657776767606534759802372592500268821465445116077444830703276861054346979768709569123373890547329122341521656891265466278787168180652670594504337322939297009633194094565807728129) (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556606951940 : Int) * 1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 ≤ (2657776767604876862460613148963971153059066355492115871587421729746920055064024472570407939998800946813771507702347107864093057482446883384394090225343401927369367857835392522751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 971530347192799938738749451814196957922318218602354983808855060980971104819923318441581702409984099720135539101922625249566366284721748237539640002323174808726588553851123531776 rfl
  have hInt114 : (2657776767604876862460613148963971153059066355492115871587421729746920055064024472570407939998800946813771507702347107864093057482446883384394090225343401927369367857835392522751 : Int) * 1099511627776 < ((1556606951940 : Int)+1) * 1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 905794212081134080701086426120425354943559841677541906245431753986612300976827313683549787742517079798019406051442301668423385314624653773845734069671537255273411446148876468223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogK : Rat) * L2.lo))) = N3.frac (1556606951940) 1099511627776 := root129_rdn_cert (1556606951940 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556606951942 : Int)-1) * 1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 < (2657776767606534759802372592500268821465445116077444830703276861054346979768709569123373890547329122341521656891265466278787168180652670594504337322939297009633194094565807728129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917083192842295061713524703850573557824874540228087287785765306231486303462491574631784567773497313936450995258666189236557592697174856921396404085941475374201731107357252911103 rfl
  have hInt118 : (2657776767606534759802372592500268821465445116077444830703276861054346979768709569123373890547329122341521656891265466278787168180652670594504337322939297009633194094565807728129 : Int) * 1099511627776 ≤ (1556606951942 : Int) * 1877324559273934019439835877934622312865878060279896890054286814967583405796750632125131490152501179518154945153364926917989751599346402011385374071994712064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 960241366431638957726311174084048755041003520051809602268521508736097102334259057493346922379003865581703949894698737681432158902171545089988969986053236689798268892642747088896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogUp - q11EdgeS001G008082P01LogDown) / q11EdgeS001G008082P01LogDown)) + ((q11EdgeS001G008082P01LogK : Rat) * L2.hi))) = N3.frac (1556606951942) 1099511627776 := root129_rup_cert (1556606951942 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G008082P01LogPositive.lo = N3.frac (389151737985) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G008082P01LogPositive.hi = N3.frac (778303475971) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556606951940 : Int) * 274877906944 = (389151737985 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogK : Rat) * L2.lo))) = q11EdgeS001G008082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556606951942 : Int) * 549755813888 = (778303475971 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P01LogY * q11EdgeS001G008082P01LogP6) / ((1 : Rat) - (q11EdgeS001G008082P01LogY ^ 2))))) + ((q11EdgeS001G008082P01LogUp - q11EdgeS001G008082P01LogDown) / q11EdgeS001G008082P01LogDown)) + ((q11EdgeS001G008082P01LogK : Rat) * L2.hi))) = q11EdgeS001G008082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G008082P01LogValue : QI := ⟨((389151737985 : Rat) / 274877906944), ((778303475971 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082P01LogValue_exact : logI q11EdgeS001G008082P01LogArgument = q11EdgeS001G008082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P01LogArgument q11EdgeS001G008082P01LogK q11EdgeS001G008082P01LogPositive q11EdgeS001G008082P01LogValue q11EdgeS001G008082P01LogK_exact q11EdgeS001G008082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01LogArgument = N3.frac (1613630633170876330584764803388141484459569) (391707816302412738282193239075577506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391707816302412738282193239075577506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391707816302412738282193239075577506249999 rfl
  have hInt7 : (0 : Int) * 391707816302412738282193239075577506250000 < (1613630633170876330584764803388141484459569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1613630633170876330584764803388141484459568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P01LogPositive.lo = N3.frac (389151737985) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G008082P01LogPositive.hi = N3.frac (778303475971) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G008082P01LogValue.lo = N3.frac (389151737985) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G008082P01LogValue.hi = N3.frac (778303475971) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389151737985 : Int) * 274877906944 = (389151737985 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G008082P01LogPositive.lo = q11EdgeS001G008082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778303475971 : Int) * 549755813888 = (778303475971 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G008082P01LogPositive.hi = q11EdgeS001G008082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P01AtanMagnitude : Rat := ((1269170358751829198087 : Rat) / 53265689112500000000)
def q11EdgeS001G008082P01AtanReduced : Rat := ((53265689112500000000 : Rat) / 1269170358751829198087)
def q11EdgeS001G008082P01AtanRatio : Rat := ((53265689112500000000 : Rat) / 1269170358751829198087)
def q11EdgeS001G008082P01AtanDown : Rat := ((46145298097 : Rat) / 1099511627776)
def q11EdgeS001G008082P01AtanUp : Rat := ((23072649049 : Rat) / 549755813888)
def q11EdgeS001G008082P01AtanIndex : Nat := 0
theorem q11EdgeS001G008082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P01AtanArgument = q11EdgeS001G008082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P01AtanArgument = N3.frac (1269170358751829198087) (53265689112500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt5 : (0 : Int) * 53265689112500000000 ≤ (1269170358751829198087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269170358751829198087 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P01AtanMagnitude = N3.frac (1269170358751829198087) (53265689112500000000) := rfl
  have hInt8 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269170358751829198087 : Int) * 53265689112500000000 = (1269170358751829198087 : Int) * 53265689112500000000 := rfl
  have hBridge11 : q11EdgeS001G008082P01AtanArgument = q11EdgeS001G008082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P01AtanMagnitude = q11EdgeS001G008082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P01AtanMagnitude = N3.frac (1269170358751829198087) (53265689112500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt5 : (1 : Int) * 53265689112500000000 < (1269170358751829198087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215904669639329198086 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53265689112500000000 * (1269170358751829198087 : Int) = (53265689112500000000 : Int) * 1 * (1269170358751829198087 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P01AtanMagnitude) = N3.frac (53265689112500000000) (1269170358751829198087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P01AtanReduced = N3.frac (53265689112500000000) (1269170358751829198087) := rfl
  have hInt14 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53265689112500000000 : Int) * 1269170358751829198087 = (53265689112500000000 : Int) * 1269170358751829198087 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P01AtanMagnitude) = q11EdgeS001G008082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P01AtanIndex_exact : atIdx q11EdgeS001G008082P01AtanReduced = q11EdgeS001G008082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P01AtanReduced = N3.frac (53265689112500000000) (1269170358751829198087) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269170358751829198087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269170358751829198086 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53265689112500000000 : Int) * 8 < (1 : Int) * 1269170358751829198087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843044845851829198086 rfl
  have hBridge13 : q11EdgeS001G008082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P01AtanIndex]
theorem q11EdgeS001G008082P01AtanRatio_exact : (q11EdgeS001G008082P01AtanReduced - (q11EdgeS001G008082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P01AtanReduced * ((q11EdgeS001G008082P01AtanIndex : Rat) / 4)) = q11EdgeS001G008082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P01AtanReduced = N3.frac (53265689112500000000) (1269170358751829198087) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53265689112500000000 : Int) * 1 - (0 : Int) * 1269170358751829198087) * (1269170358751829198087 : Int) = (53265689112500000000 : Int) * 1269170358751829198087 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P01AtanReduced - ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (53265689112500000000) (1269170358751829198087) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53265689112500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269170358751829198087 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P01AtanReduced * ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P01AtanReduced * ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53265689112500000000 : Int) * 1 * (1269170358751829198087 : Int) = (53265689112500000000 : Int) * 1269170358751829198087 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P01AtanReduced - ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P01AtanReduced * ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53265689112500000000) (1269170358751829198087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P01AtanRatio = N3.frac (53265689112500000000) (1269170358751829198087) := rfl
  have hInt35 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269170358751829198087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53265689112500000000 : Int) * 1269170358751829198087 = (53265689112500000000 : Int) * 1269170358751829198087 := rfl
  have hBridge38 : ((q11EdgeS001G008082P01AtanReduced - ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P01AtanReduced * ((q11EdgeS001G008082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P01AtanDown_exact : rdn q11EdgeS001G008082P01AtanRatio = q11EdgeS001G008082P01AtanDown := by
  have hBridge1 : q11EdgeS001G008082P01AtanRatio = N3.frac (53265689112500000000) (1269170358751829198087) := rfl
  have hInt2 : 0 < (1269170358751829198087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46145298097 : Int) * 1269170358751829198087 ≤ (53265689112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215644599046922859561 rfl
  have hInt4 : (53265689112500000000 : Int) * 1099511627776 < ((46145298097 : Int)+1) * 1269170358751829198087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053525759704906338525 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P01AtanRatio) = N3.frac (46145298097) 1099511627776 := root129_rdn_cert (46145298097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46145298097 : Int) * 1099511627776 = (46145298097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P01AtanRatio) = q11EdgeS001G008082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P01AtanUp_exact : rup q11EdgeS001G008082P01AtanRatio = q11EdgeS001G008082P01AtanUp := by
  have hBridge1 : q11EdgeS001G008082P01AtanRatio = N3.frac (53265689112500000000) (1269170358751829198087) := rfl
  have hInt2 : 0 < (1269170358751829198087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46145298098 : Int)-1) * 1269170358751829198087 < (53265689112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215644599046922859560 rfl
  have hInt4 : (53265689112500000000 : Int) * 1099511627776 ≤ (46145298098 : Int) * 1269170358751829198087 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1053525759704906338526 rfl
  have hBridge5 : (rup q11EdgeS001G008082P01AtanRatio) = N3.frac (46145298098) 1099511627776 := root129_rup_cert (46145298098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P01AtanUp = N3.frac (23072649049) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46145298098 : Int) * 549755813888 = (23072649049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P01AtanRatio) = q11EdgeS001G008082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P01AtanH0 : Rat := ((8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G008082P01AtanH1 : Rat := ((2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G008082P01AtanH2 : Rat := ((1222886631384271343035750730687047011192414266335486353077716848341185536613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082P01AtanH3 : Rat := ((144490728752185988508911311677152696763049036914559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082P01AtanH4 : Rat := ((13279019518932771995375255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P01AtanP1 : Rat := ((2129388536460991821409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082P01AtanP2 : Rat := ((4534295539211484695608681393853987350745281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082P01AtanP3 : Rat := ((9655276942123147149796381811628955502231530944515929621801520929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082P01AtanP4 : Rat := ((20559836036913168744775159644125570346926775745239398420189918849745809592946143768961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082P01AtanP5 : Rat := ((43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082P01AtanP6 : Rat := ((93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082P01AtanH6_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 6 0 = q11EdgeS001G008082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P01AtanH5_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 5 1 = q11EdgeS001G008082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2129388536460991821409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH6)) = q11EdgeS001G008082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P01AtanDown ^ 2) 5 0 q11EdgeS001G008082P01AtanH6 q11EdgeS001G008082P01AtanH5 q11EdgeS001G008082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4eb4839723e6aa8 : q11EdgeS001G008082P01AtanH4 = N3.frac (13279019518932771995375255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanH4_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 4 2 = q11EdgeS001G008082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH4 = N3.frac (13279019518932771995375255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4eb4839723e6aa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2129388536460991821409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2129388536460991821409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH5) = N3.frac (-2129388536460991821409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2129388536460991821409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279019518932771995375255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH5)) = N3.frac (13279019518932771995375255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279019518932771995375255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279019518932771995375255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH5)) = q11EdgeS001G008082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P01AtanDown ^ 2) 4 1 q11EdgeS001G008082P01AtanH5 q11EdgeS001G008082P01AtanH4 q11EdgeS001G008082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c1738c8d9223cd6 : q11EdgeS001G008082P01AtanH3 = N3.frac (144490728752185988508911311677152696763049036914559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanH3_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 3 3 = q11EdgeS001G008082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH3 = N3.frac (144490728752185988508911311677152696763049036914559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c1738c8d9223cd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P01AtanH4 = N3.frac (13279019518932771995375255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4eb4839723e6aa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2129388536460991821409 : Int) * (13279019518932771995375255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28276191939057199036212394537046026126897834295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH4) = N3.frac (-28276191939057199036212394537046026126897834295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28276191939057199036212394537046026126897834295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144490728752185988508911311677152696763049036914559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH4)) = N3.frac (144490728752185988508911311677152696763049036914559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144490728752185988508911311677152696763049036914559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144490728752185988508911311677152696763049036914559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH4)) = q11EdgeS001G008082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P01AtanDown ^ 2) 3 2 q11EdgeS001G008082P01AtanH4 q11EdgeS001G008082P01AtanH3 q11EdgeS001G008082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97849f1ec8bc39bb : q11EdgeS001G008082P01AtanH2 = N3.frac (1222886631384271343035750730687047011192414266335486353077716848341185536613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanH2_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 2 4 = q11EdgeS001G008082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH2 = N3.frac (1222886631384271343035750730687047011192414266335486353077716848341185536613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97849f1ec8bc39bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P01AtanH3 = N3.frac (144490728752185988508911311677152696763049036914559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c1738c8d9223cd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2129388536460991821409 : Int) * (144490728752185988508911311677152696763049036914559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-307676901429799473094887465559104055206414839863516980111249830919993631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH3) = N3.frac (-307676901429799473094887465559104055206414839863516980111249830919993631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-307676901429799473094887465559104055206414839863516980111249830919993631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222886631384271343035750730687047011192414266335486353077716848341185536613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH3)) = N3.frac (1222886631384271343035750730687047011192414266335486353077716848341185536613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222886631384271343035750730687047011192414266335486353077716848341185536613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222886631384271343035750730687047011192414266335486353077716848341185536613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH3)) = q11EdgeS001G008082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P01AtanDown ^ 2) 2 3 q11EdgeS001G008082P01AtanH3 q11EdgeS001G008082P01AtanH2 q11EdgeS001G008082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_113076780daa2da1 : q11EdgeS001G008082P01AtanH1 = N3.frac (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanH1_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 1 5 = q11EdgeS001G008082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH1 = N3.frac (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_113076780daa2da1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P01AtanH2 = N3.frac (1222886631384271343035750730687047011192414266335486353077716848341185536613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97849f1ec8bc39bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2129388536460991821409 : Int) * (1222886631384271343035750730687047011192414266335486353077716848341185536613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2604000774261065944152202673498954686069315060550836031830210859668930661160700609361633926747717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH2) = N3.frac (-2604000774261065944152202673498954686069315060550836031830210859668930661160700609361633926747717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2604000774261065944152202673498954686069315060550836031830210859668930661160700609361633926747717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH2)) = N3.frac (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH2)) = q11EdgeS001G008082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P01AtanDown ^ 2) 1 4 q11EdgeS001G008082P01AtanH2 q11EdgeS001G008082P01AtanH1 q11EdgeS001G008082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6952acfe8a60fcc5 : q11EdgeS001G008082P01AtanH0 = N3.frac (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanH0_exact : hsum (-q11EdgeS001G008082P01AtanDown ^ 2) 0 6 = q11EdgeS001G008082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge8 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (-2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P01AtanH0 = N3.frac (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6952acfe8a60fcc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P01AtanH1 = N3.frac (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_113076780daa2da1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2129388536460991821409 : Int) * (2464461025714390079222097867952333737680054408261383113257002846174994852615479134667159576484997563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5247795056711119821963236065929855957451340991733421988628086180702306165400918811365859011647218074780413840530296226267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH1) = N3.frac (-5247795056711119821963236065929855957451340991733421988628086180702306165400918811365859011647218074780413840530296226267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5247795056711119821963236065929855957451340991733421988628086180702306165400918811365859011647218074780413840530296226267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH1)) = N3.frac (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P01AtanDown ^ 2)) * q11EdgeS001G008082P01AtanH1)) = q11EdgeS001G008082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P01AtanDown ^ 2) 0 5 q11EdgeS001G008082P01AtanH1 q11EdgeS001G008082P01AtanH0 q11EdgeS001G008082P01AtanH1_exact hBridge33
theorem q11EdgeS001G008082P01AtanP0_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40ccdecc5894db4e : q11EdgeS001G008082P01AtanP1 = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanP1_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP1 = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40ccdecc5894db4e
  have hBridge2 : q11EdgeS001G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge10 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2129388536460991821409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01AtanP0 * (q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2129388536460991821409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2129388536460991821409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P01AtanP0 * (q11EdgeS001G008082P01AtanDown ^ 2)) = q11EdgeS001G008082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01AtanDown ^ 2) 0 q11EdgeS001G008082P01AtanP0 q11EdgeS001G008082P01AtanP1 q11EdgeS001G008082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09b72ed1b1306552 : q11EdgeS001G008082P01AtanP2 = N3.frac (4534295539211484695608681393853987350745281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanP2_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP2 = N3.frac (4534295539211484695608681393853987350745281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09b72ed1b1306552
  have hBridge2 : q11EdgeS001G008082P01AtanP1 = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40ccdecc5894db4e
  have hBridge3 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge10 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2129388536460991821409 : Int) * (2129388536460991821409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4534295539211484695608681393853987350745281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01AtanP1 * (q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (4534295539211484695608681393853987350745281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4534295539211484695608681393853987350745281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4534295539211484695608681393853987350745281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P01AtanP1 * (q11EdgeS001G008082P01AtanDown ^ 2)) = q11EdgeS001G008082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01AtanDown ^ 2) 1 q11EdgeS001G008082P01AtanP1 q11EdgeS001G008082P01AtanP2 q11EdgeS001G008082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_757dff74c7317f86 : q11EdgeS001G008082P01AtanP3 = N3.frac (9655276942123147149796381811628955502231530944515929621801520929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanP3_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP3 = N3.frac (9655276942123147149796381811628955502231530944515929621801520929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_757dff74c7317f86
  have hBridge2 : q11EdgeS001G008082P01AtanP2 = N3.frac (4534295539211484695608681393853987350745281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09b72ed1b1306552
  have hBridge3 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge10 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4534295539211484695608681393853987350745281 : Int) * (2129388536460991821409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9655276942123147149796381811628955502231530944515929621801520929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01AtanP2 * (q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (9655276942123147149796381811628955502231530944515929621801520929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9655276942123147149796381811628955502231530944515929621801520929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9655276942123147149796381811628955502231530944515929621801520929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P01AtanP2 * (q11EdgeS001G008082P01AtanDown ^ 2)) = q11EdgeS001G008082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01AtanDown ^ 2) 2 q11EdgeS001G008082P01AtanP2 q11EdgeS001G008082P01AtanP3 q11EdgeS001G008082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aef656416deb41e5 : q11EdgeS001G008082P01AtanP4 = N3.frac (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanP4_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP4 = N3.frac (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aef656416deb41e5
  have hBridge2 : q11EdgeS001G008082P01AtanP3 = N3.frac (9655276942123147149796381811628955502231530944515929621801520929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_757dff74c7317f86
  have hBridge3 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge10 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9655276942123147149796381811628955502231530944515929621801520929 : Int) * (2129388536460991821409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01AtanP3 * (q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P01AtanP3 * (q11EdgeS001G008082P01AtanDown ^ 2)) = q11EdgeS001G008082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01AtanDown ^ 2) 3 q11EdgeS001G008082P01AtanP3 q11EdgeS001G008082P01AtanP4 q11EdgeS001G008082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_862e7069f1a78f2c : q11EdgeS001G008082P01AtanP5 = N3.frac (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanP5_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP5 = N3.frac (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_862e7069f1a78f2c
  have hBridge2 : q11EdgeS001G008082P01AtanP4 = N3.frac (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aef656416deb41e5
  have hBridge3 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge10 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20559836036913168744775159644125570346926775745239398420189918849745809592946143768961 : Int) * (2129388536460991821409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01AtanP4 * (q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P01AtanP4 * (q11EdgeS001G008082P01AtanDown ^ 2)) = q11EdgeS001G008082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01AtanDown ^ 2) 4 q11EdgeS001G008082P01AtanP4 q11EdgeS001G008082P01AtanP5 q11EdgeS001G008082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c6c7700c90b5a55 : q11EdgeS001G008082P01AtanP6 = N3.frac (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanP6_exact : (q11EdgeS001G008082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P01AtanP6 = N3.frac (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c6c7700c90b5a55
  have hBridge2 : q11EdgeS001G008082P01AtanP5 = N3.frac (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_862e7069f1a78f2c
  have hBridge3 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46145298097 : Int) * (46145298097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2129388536460991821409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P01AtanDown ^ 2) = (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanDown) := pow_two q11EdgeS001G008082P01AtanDown
  have hBridge10 : (q11EdgeS001G008082P01AtanDown ^ 2) = N3.frac (2129388536460991821409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43779879168520490615084732661402500337731618024696365947838517779889821271502567967950933725592107469486049 : Int) * (2129388536460991821409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P01AtanP5 * (q11EdgeS001G008082P01AtanDown ^ 2)) = N3.frac (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P01AtanP5 * (q11EdgeS001G008082P01AtanDown ^ 2)) = q11EdgeS001G008082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P01AtanDown ^ 2) 5 q11EdgeS001G008082P01AtanP5 q11EdgeS001G008082P01AtanP6 q11EdgeS001G008082P01AtanP5_exact hBridge19
def q11EdgeS001G008082P01AtanSeries : QI := ⟨((6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Rat) / (45045 * 2 ^ 520)), ((6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082P01AtanShifted : QI := ⟨((6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Rat) / (45045 * 2 ^ 520)), ((6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082P01AtanPositive : QI := ⟨((4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G008082P01AtanValue : QI := ⟨((1680990592755 : Rat) / 1099511627776), ((1680990592757 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9edf72a1ec2ba15b : q11EdgeS001G008082P01AtanSeries.lo = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f358533ad44620a : q11EdgeS001G008082P01AtanSeries.hi = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanSeries_exact : atser q11EdgeS001G008082P01AtanRatio = q11EdgeS001G008082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P01AtanRatio q11EdgeS001G008082P01AtanDown q11EdgeS001G008082P01AtanUp q11EdgeS001G008082P01AtanH0 q11EdgeS001G008082P01AtanP6 q11EdgeS001G008082P01AtanSeries
    q11EdgeS001G008082P01AtanDown_exact q11EdgeS001G008082P01AtanUp_exact q11EdgeS001G008082P01AtanH0_exact q11EdgeS001G008082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01AtanDown = N3.frac (46145298097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P01AtanUp = N3.frac (23072649049) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P01AtanH0 = N3.frac (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6952acfe8a60fcc5
  have hBridge7 : q11EdgeS001G008082P01AtanP6 = N3.frac (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c6c7700c90b5a55
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46145298097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46145298097 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46145298097 : Int) * (8942248032514427143335796694924506288594979231161526049969606584232641704122953820580355290104030367850624077045039768321573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (412642701117689988982418485458278709597766427919472491133278413619229191434547777990845548404021395465607613202728855004418803440946581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanH0) = N3.frac (412642701117689988982418485458278709597766427919472491133278413619229191434547777990845548404021395465607613202728855004418803440946581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46145298097 : Int) * (93224372829094911035819215822201455541349606369677042770801546222206839756584751384804974799538124333306514371887511617625023041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) = N3.frac (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) / (13 : Rat)) = N3.frac (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((412642701117689988982418485458278709597766427919472491133278413619229191434547777990845548404021395465607613202728855004418803440946581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanH0) - ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) / (13 : Rat))) = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((412642701117689988982418485458278709597766427919472491133278413619229191434547777990845548404021395465607613202728855004418803440946581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4301866474104451904453572758716265116742870095622357120276056198052258821759914271296459118333259565276678491362763940146857367393438452977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6485107403537071780923103115176629838920903566389148557858386727411482014258440343512845497213883037749256705953874470386564713225945095495145186377548067760633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanH0) + ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) / (13 : Rat))) = N3.frac (6485107403537071780923103115176629838920903566389148557858386727411482014258440343512845497213883037749256705953874470386564713225945095495145186377548067760633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23072649049 : Int) * 1099511627776 - (46145298097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082P01AtanUp - q11EdgeS001G008082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6485107403537071780923103115176629838920903566389148557858386727411482014258440343512845497213883037749256705953874470386564713225945095495145186377548067760633 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanH0) + ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P01AtanUp - q11EdgeS001G008082P01AtanDown)) = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P01AtanSeries.lo = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9edf72a1ec2ba15b
  have hBridge52 : q11EdgeS001G008082P01AtanSeries.hi = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f358533ad44620a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanH0) - ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) / (13 : Rat))) = q11EdgeS001G008082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanH0) + ((q11EdgeS001G008082P01AtanDown * q11EdgeS001G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P01AtanUp - q11EdgeS001G008082P01AtanDown)) = q11EdgeS001G008082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d5645c15a5685d3 : q11EdgeS001G008082P01AtanShifted.lo = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29249607483fa3bb : q11EdgeS001G008082P01AtanShifted.hi = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanShifted_exact : atanS q11EdgeS001G008082P01AtanReduced = q11EdgeS001G008082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P01AtanReduced q11EdgeS001G008082P01AtanRatio q11EdgeS001G008082P01AtanIndex q11EdgeS001G008082P01AtanSeries q11EdgeS001G008082P01AtanShifted
    q11EdgeS001G008082P01AtanIndex_exact q11EdgeS001G008082P01AtanRatio_exact q11EdgeS001G008082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01AtanSeries.lo = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9edf72a1ec2ba15b
  have hBridge5 : q11EdgeS001G008082P01AtanSeries.hi = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f358533ad44620a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P01AtanSeries.lo) = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P01AtanSeries.hi) = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P01AtanShifted.lo = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d5645c15a5685d3
  have hBridge17 : q11EdgeS001G008082P01AtanShifted.hi = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29249607483fa3bb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P01AtanSeries.lo) = q11EdgeS001G008082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P01AtanSeries.hi) = q11EdgeS001G008082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_84ce421310ef241c : q11EdgeS001G008082P01AtanPositive.lo = N3.frac (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5382c1e008347106 : q11EdgeS001G008082P01AtanPositive.hi = N3.frac (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P01AtanPositive_exact : atanP q11EdgeS001G008082P01AtanMagnitude = q11EdgeS001G008082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P01AtanMagnitude q11EdgeS001G008082P01AtanReduced q11EdgeS001G008082P01AtanShifted q11EdgeS001G008082P01AtanPositive
    q11EdgeS001G008082P01AtanReduced_exact q11EdgeS001G008082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01AtanMagnitude = N3.frac (1269170358751829198087) (53265689112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt7 : (1 : Int) * 53265689112500000000 < (1269170358751829198087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215904669639329198086 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P01AtanShifted.lo = N3.frac (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d5645c15a5685d3
  have hBridge24 : q11EdgeS001G008082P01AtanShifted.hi = N3.frac (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29249607483fa3bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6485107403677690944372086985239213886136936742631594161194730352901932739504765213487981839572202226161751701794768874498928474554270549559618727189169908738553 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P01AtanShifted.hi) = N3.frac (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6485107403537071751111168449632778141057644348485431298830296964748547170745370891010691862417677137664795015904385683019182768081990990277423630341019588630023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P01AtanShifted.lo) = N3.frac (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P01AtanPositive.lo = N3.frac (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84ce421310ef241c
  have hBridge46 : q11EdgeS001G008082P01AtanPositive.hi = N3.frac (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5382c1e008347106
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P01AtanShifted.hi) = q11EdgeS001G008082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P01AtanShifted.lo) = q11EdgeS001G008082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P01AtanValue_exact : atanI q11EdgeS001G008082P01AtanArgument = q11EdgeS001G008082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P01AtanArgument q11EdgeS001G008082P01AtanMagnitude q11EdgeS001G008082P01AtanPositive q11EdgeS001G008082P01AtanValue
    q11EdgeS001G008082P01AtanMagnitude_exact q11EdgeS001G008082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01AtanArgument = N3.frac (1269170358751829198087) (53265689112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt7 : (0 : Int) * 53265689112500000000 ≤ (1269170358751829198087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269170358751829198087 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P01AtanPositive.lo = N3.frac (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84ce421310ef241c
  have hBridge10 : q11EdgeS001G008082P01AtanPositive.hi = N3.frac (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5382c1e008347106
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680990592755 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2613542233030515646008397210560272000443847328591665333837606344065437862789579854491220684451938932634113210023682755282726000724362395547795162269439637440112748749737951232 rfl
  have hInt13 : (4508580988291630732423043604547246296646031049354233628510335198532652460311107864138970071078898784037841504920587142729646236872573277801063036363092642363804539335833499307 : Int) * 1099511627776 < ((1680990592755 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 335455365623118564686485387311712075788125490688531735007890849452369074391391452003117341724468122543120603706836112689477825697825755053948508235829200959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P01AtanPositive.lo) = N3.frac (1680990592755) 1099511627776 := root129_rdn_cert (1680990592755 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680990592757 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2613542874444385473170456454429626520193216127267270888831384452538526928791562755400322331672923971184749396899935559067018295045907669956552151285920949945878453218101428223 rfl
  have hInt17 : (4508580988294312830697922689365283215889036643567389685029732698969259316641499334833985443524861568436237204105469711900638639661476565639195904113675688526598146909551249749 : Int) * 1099511627776 ≤ (1680990592757 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335454724209248737524426143442357556038756692012926180014112740979280008389408551094015694503483083992484416830583308905185531376280480645191519219347888454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G008082P01AtanPositive.hi) = N3.frac (1680990592757) 1099511627776 := root129_rup_cert (1680990592757 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P01AtanValue.lo = N3.frac (1680990592755) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082P01AtanValue.hi = N3.frac (1680990592757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680990592755 : Int) * 1099511627776 = (1680990592755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P01AtanPositive.lo) = q11EdgeS001G008082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680990592757 : Int) * 1099511627776 = (1680990592757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P01AtanPositive.hi) = q11EdgeS001G008082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P01 : EV := ⟨⟨((-254150983633 : Rat) / 549755813888), ((-508301967263 : Rat) / 1099511627776)⟩, ⟨((389151737985 : Rat) / 549755813888), ((778303475971 : Rat) / 1099511627776)⟩, ⟨((1680990592755 : Rat) / 1099511627776), ((1680990592757 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082P01AtU_exact : edge q11EdgeS001G008082P01U q11EdgeS001G008082Y = q11EdgeS001G008082P01 := by
  refine q11Edge082_exact q11EdgeS001G008082P01U q11EdgeS001G008082Y q11EdgeS001G008082P01LogArgument q11EdgeS001G008082P01AtanArgument q11EdgeS001G008082P01LogValue q11EdgeS001G008082P01AtanValue q11EdgeS001G008082P01
    q11EdgeS001G008082P01LogArgument_exact q11EdgeS001G008082P01AtanArgument_exact q11EdgeS001G008082P01LogValue_exact q11EdgeS001G008082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P01U = N3.frac (1269170358751829198087) (625865653557065502500) := rfl
  have hBridge5 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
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
  have hInt17 : 0 < (625865653557065502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625865653557065502499 rfl
  have hInt18 : (0 : Int) * 625865653557065502500 ≤ (1269170358751829198087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269170358751829198087 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P01LogValue.lo = N3.frac (389151737985) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G008082P01LogValue.hi = N3.frac (778303475971) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389151737985 : Int) * (549755813888 : Int) = (389151737985 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) = N3.frac (389151737985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778303475971 : Int) * (1099511627776 : Int) = (778303475971 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) = N3.frac (778303475971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P01AtanValue.lo = N3.frac (1680990592755) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082P01AtanValue.hi = N3.frac (1680990592757) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389151737985 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160604075903 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160604075903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269170358751829198087 : Int) * (-160604075903 : Int) * (344073281755809587579815198720000 : Int) = (-203833932630816516869656170397561 : Int) * 625865653557065502500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) - (1 : Rat))) = N3.frac (-203833932630816516869656170397561) (344073281755809587579815198720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1680990592755 : Int) * (4300916021947619844747689984 : Int) = (559619514467030780499609375 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.lo) = N3.frac (559619514467030780499609375) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203833932630816516869656170397561 : Int) * 4300916021947619844747689984 + (559619514467030780499609375 : Int) * 344073281755809587579815198720000) * (344073281755809587579815198720000 : Int) = (-159064371473454054429687420397561 : Int) * 344073281755809587579815198720000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.lo)) = N3.frac (-159064371473454054429687420397561) (344073281755809587579815198720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778303475971 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321208151805 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321208151805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8095841923666107943054475264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269170358751829198087 : Int) * (-321208151805 : Int) * (8095841923666107943054475264000 : Int) = (-4796092532474868980947770724671 : Int) * 625865653557065502500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) - (1 : Rat))) = N3.frac (-4796092532474868980947770724671) (8095841923666107943054475264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1680990592757 : Int) * (4300916021947619844747689984 : Int) = (559619514467696601613515625 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.hi) = N3.frac (559619514467696601613515625) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8095841923666107943054475264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137629312702323835031926079488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4796092532474868980947770724671 : Int) * 4300916021947619844747689984 + (559619514467696601613515625 : Int) * 8095841923666107943054475264000) * (137629312702323835031926079488000 : Int) = (-63625748589106481424479602319407 : Int) * 8095841923666107943054475264000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.hi)) = N3.frac (-63625748589106481424479602319407) (137629312702323835031926079488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344073281755809587579815198720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-508301967266 : Int) * 344073281755809587579815198720000 ≤ (-159064371473454054429687420397561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202913032191666361910004929265664 rfl
  have hInt80 : (-159064371473454054429687420397561 : Int) * 1099511627776 < ((-508301967266 : Int)+1) * 344073281755809587579815198720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141160249564143225669810269454335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.lo))) = N3.frac (-508301967266) 1099511627776 := root129_rdn_cert (-508301967266 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137629312702323835031926079488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-508301967263 : Int)-1) * 137629312702323835031926079488000 < (-63625748589106481424479602319407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108426598703551690856902235783167 rfl
  have hInt84 : (-63625748589106481424479602319407 : Int) * 1099511627776 ≤ (-508301967263 : Int) * 137629312702323835031926079488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29202713998772144175023843704832 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.hi))) = N3.frac (-508301967263) 1099511627776 := root129_rup_cert (-508301967263 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P01.g.lo = N3.frac (-254150983633) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-508301967266 : Int) * 549755813888 = (-254150983633 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.lo))) = q11EdgeS001G008082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P01.g.hi = N3.frac (-508301967263) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-508301967263 : Int) * 1099511627776 = (-508301967263 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P01AtanValue.hi))) = q11EdgeS001G008082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P01.l.lo = N3.frac (389151737985) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389151737985 : Int) * 549755813888 = (389151737985 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.lo) = q11EdgeS001G008082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P01.l.hi = N3.frac (778303475971) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778303475971 : Int) * 1099511627776 = (778303475971 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P01LogValue.hi) = q11EdgeS001G008082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P01.a.lo = N3.frac (1680990592755) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680990592755 : Int) * 1099511627776 = (1680990592755 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082P01AtanValue.lo = q11EdgeS001G008082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P01.a.hi = N3.frac (1680990592757) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680990592757 : Int) * 1099511627776 = (1680990592757 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082P01AtanValue.hi = q11EdgeS001G008082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P01_exact : edge (q11EdgeS001G008082X - pinnedEdge 1) q11EdgeS001G008082Y = q11EdgeS001G008082P01 := by
  rw [q11EdgeS001G008082P01U_exact]
  exact q11EdgeS001G008082P01AtU_exact

end Li2Lean.P0.Q11Data
end
