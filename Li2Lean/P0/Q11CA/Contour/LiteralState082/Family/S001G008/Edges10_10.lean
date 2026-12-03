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
def q11EdgeS001G008082F01U : Rat := ((4885336918342654030549 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082F01LogArgument : Rat := ((23877865740268217499353095800615475025241401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082F01AtanArgument : Rat := ((4885336918342654030549 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082F01U_exact : q11EdgeS001G008082X + frequencyEdge 1 = q11EdgeS001G008082F01U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 2 + (3 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (4885336918342654030549 : Int) * 1251731307114131005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G008082X + frequencyEdge 1) = N3.frac (4885336918342654030549) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082F01U = N3.frac (4885336918342654030549) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4885336918342654030549 : Int) * 1251731307114131005000 = (4885336918342654030549 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X + frequencyEdge 1) = q11EdgeS001G008082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082F01LogArgument_exact : q11EdgeS001G008082F01U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082F01LogArgument := by
  have hBridge1 : q11EdgeS001G008082F01U = N3.frac (4885336918342654030549) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4885336918342654030549 : Int) * (4885336918342654030549 : Int) * (1566831265209650953128772956302310025000000 : Int) = (23866516805721699495202470800615475025241401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082F01U * q11EdgeS001G008082F01U) = N3.frac (23866516805721699495202470800615475025241401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01U ^ 2) = (q11EdgeS001G008082F01U * q11EdgeS001G008082F01U) := pow_two q11EdgeS001G008082F01U
  have hBridge8 : (q11EdgeS001G008082F01U ^ 2) = N3.frac (23866516805721699495202470800615475025241401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23866516805721699495202470800615475025241401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (23877865740268217499353095800615475025241401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082F01U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (23877865740268217499353095800615475025241401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082F01LogArgument = N3.frac (23877865740268217499353095800615475025241401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23877865740268217499353095800615475025241401 : Int) * 1566831265209650953128772956302310025000000 = (23877865740268217499353095800615475025241401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082F01U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082F01AtanArgument_exact : q11EdgeS001G008082F01U / q11EdgeS001G008082Y = q11EdgeS001G008082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G008082F01U = N3.frac (4885336918342654030549) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4885336918342654030549 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (4885336918342654030549 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082F01U / q11EdgeS001G008082Y) = N3.frac (4885336918342654030549) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082F01AtanArgument = N3.frac (4885336918342654030549) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4885336918342654030549 : Int) * 106531378225000000000 = (4885336918342654030549 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082F01U / q11EdgeS001G008082Y) = q11EdgeS001G008082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082F01LogK : Int := 4
def q11EdgeS001G008082F01LogDown : Rat := ((130907079441 : Rat) / 137438953472)
def q11EdgeS001G008082F01LogUp : Rat := ((1047256635529 : Rat) / 1099511627776)
def q11EdgeS001G008082F01LogY : Rat := ((-6531874031 : Rat) / 268346032913)
theorem q11EdgeS001G008082F01LogK_exact : logRed q11EdgeS001G008082F01LogArgument = q11EdgeS001G008082F01LogK := by
  have hBridge1 : q11EdgeS001G008082F01LogArgument = N3.frac (23877865740268217499353095800615475025241401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (239668600325946030736315442601614454718601 : Int) * 23877865740268217499353095800615475025241401 + (-3652451152725244481022914934574607054456142 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082F01LogArgument.num = (23877865740268217499353095800615475025241401 : Int) ∧ q11EdgeS001G008082F01LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (239668600325946030736315442601614454718601) (-3652451152725244481022914934574607054456142) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23877865740268217499353095800615475025241401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23877865740268217499353095800615475025241401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23877865740268217499353095800615475025241401 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25069300243354415250060367300836960400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23877865740268217499353095800615475025241401 : Int) * 1 * (25069300243354415250060367300836960400000000 : Int) = (23877865740268217499353095800615475025241401 : Int) * 1566831265209650953128772956302310025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082F01LogArgument / pow2z (4 : Int)) = N3.frac (23877865740268217499353095800615475025241401) (25069300243354415250060367300836960400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25069300243354415250060367300836960400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25069300243354415250060367300836960399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23877865740268217499353095800615475025241401 : Int) * 3 ≤ (4 : Int) * 25069300243354415250060367300836960400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28643603752613008502182181801501416524275797 rfl
  have hBridge42 : (q11EdgeS001G008082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25069300243354415250060367300836960400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25069300243354415250060367300836960399999999 rfl
  have hInt45 : (2 : Int) * 25069300243354415250060367300836960400000000 ≤ (23877865740268217499353095800615475025241401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21494996734095821997938552800172504275724203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G008082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23877865740268217499353095800615475025241401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G008082F01LogDown_exact : rdn (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK) = q11EdgeS001G008082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogArgument = N3.frac (23877865740268217499353095800615475025241401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25069300243354415250060367300836960400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23877865740268217499353095800615475025241401 : Int) * 1 * (25069300243354415250060367300836960400000000 : Int) = (23877865740268217499353095800615475025241401 : Int) * 1566831265209650953128772956302310025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK) = N3.frac (23877865740268217499353095800615475025241401) (25069300243354415250060367300836960400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25069300243354415250060367300836960400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047256635528 : Int) * 25069300243354415250060367300836960400000000 ≤ (23877865740268217499353095800615475025241401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2474497889695532349169120684478409656754176 rfl
  have hInt18 : (23877865740268217499353095800615475025241401 : Int) * 1099511627776 < ((1047256635528 : Int)+1) * 25069300243354415250060367300836960400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22594802353658882900891246616358550743245823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK)) = N3.frac (1047256635528) 1099511627776 := root129_rdn_cert (1047256635528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F01LogDown = N3.frac (130907079441) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047256635528 : Int) * 137438953472 = (130907079441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK)) = q11EdgeS001G008082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F01LogUp_exact : rup (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK) = q11EdgeS001G008082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogArgument = N3.frac (23877865740268217499353095800615475025241401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25069300243354415250060367300836960400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23877865740268217499353095800615475025241401 : Int) * 1 * (25069300243354415250060367300836960400000000 : Int) = (23877865740268217499353095800615475025241401 : Int) * 1566831265209650953128772956302310025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK) = N3.frac (23877865740268217499353095800615475025241401) (25069300243354415250060367300836960400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25069300243354415250060367300836960400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047256635529 : Int)-1) * 25069300243354415250060367300836960400000000 < (23877865740268217499353095800615475025241401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474497889695532349169120684478409656754175 rfl
  have hInt18 : (23877865740268217499353095800615475025241401 : Int) * 1099511627776 ≤ (1047256635529 : Int) * 25069300243354415250060367300836960400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22594802353658882900891246616358550743245824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK)) = N3.frac (1047256635529) 1099511627776 := root129_rup_cert (1047256635529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F01LogUp = N3.frac (1047256635529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047256635529 : Int) * 1099511627776 = (1047256635529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082F01LogArgument / pow2z q11EdgeS001G008082F01LogK)) = q11EdgeS001G008082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F01LogY_exact : logCoordinate q11EdgeS001G008082F01LogDown = q11EdgeS001G008082F01LogY := by
  have hBridge1 : q11EdgeS001G008082F01LogDown = N3.frac (130907079441) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((130907079441 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-6531874031 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082F01LogDown - (1 : Rat)) = N3.frac (-6531874031) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((130907079441 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (268346032913 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082F01LogDown + (1 : Rat)) = N3.frac (268346032913) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6531874031 : Int) * 137438953472 * (268346032913 : Int) = (-6531874031 : Int) * 137438953472 * (268346032913 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082F01LogDown - (1 : Rat)) / (q11EdgeS001G008082F01LogDown + (1 : Rat))) = N3.frac (-6531874031) (268346032913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082F01LogDown = ((q11EdgeS001G008082F01LogDown - (1 : Rat)) / (q11EdgeS001G008082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082F01LogDown = N3.frac (-6531874031) (268346032913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt23 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6531874031 : Int) * 268346032913 = (-6531874031 : Int) * 268346032913 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082F01LogDown = q11EdgeS001G008082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082F01LogH0 : Rat := ((958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156 : Rat) / 958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255)
def q11EdgeS001G008082F01LogH1 : Rat := ((4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541 : Rat) / 13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895)
def q11EdgeS001G008082F01LogH2 : Rat := ((36981976174126345341068677904849746691272212267287170947058147104973216 : Rat) / 184831621983365777561664204668976919298937448640992788590276421076429455)
def q11EdgeS001G008082F01LogH3 : Rat := ((73369922199113023363244196056487316338984855065 : Rat) / 513352772338606716622159789428135149470060482339)
def q11EdgeS001G008082F01LogH4 : Rat := ((792489515586805341621908 : Rat) / 7128949744634343047291331)
def q11EdgeS001G008082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F01LogP1 : Rat := ((42665378356852188961 : Rat) / 72009593380144879265569)
def q11EdgeS001G008082F01LogP2 : Rat := ((1820334510333351191640469282257250259521 : Rat) / 5185381538773805218405654438668031812828893761)
def q11EdgeS001G008082F01LogP3 : Rat := ((77665260619407689251797508564553543449841878160854181347681 : Rat) / 373397216128011671841745868018135190502903936648470279980356406215009)
def q11EdgeS001G008082F01LogP4 : Rat := ((3313617729510561456296662511143727567714004725727886181107634763867621851149441 : Rat) / 26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121)
def q11EdgeS001G008082F01LogP5 : Rat := ((141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801 : Rat) / 1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849)
def q11EdgeS001G008082F01LogP6 : Rat := ((6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761 : Rat) / 139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081)
theorem q11EdgeS001G008082F01LogH6_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 6 0 = q11EdgeS001G008082F01LogH6 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082F01LogH5_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 5 1 = q11EdgeS001G008082F01LogH5 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42665378356852188961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72009593380144879265569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH6)) = q11EdgeS001G008082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 5 0 q11EdgeS001G008082F01LogH6 q11EdgeS001G008082F01LogH5 q11EdgeS001G008082F01LogH6_exact hBridge32
theorem q11EdgeS001G008082F01LogH4_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 4 2 = q11EdgeS001G008082F01LogH4 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH4 = N3.frac (792489515586805341621908) (7128949744634343047291331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (792105527181593671921259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42665378356852188961 : Int) * (1 : Int) * (792105527181593671921259 : Int) = (42665378356852188961 : Int) * 72009593380144879265569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH5) = N3.frac (42665378356852188961) (792105527181593671921259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (792105527181593671921259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7128949744634343047291331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 792105527181593671921259 + (42665378356852188961 : Int) * 9) * (7128949744634343047291331 : Int) = (792489515586805341621908 : Int) * 9 * 792105527181593671921259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH5)) = N3.frac (792489515586805341621908) (7128949744634343047291331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7128949744634343047291331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7128949744634343047291331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (792489515586805341621908 : Int) * 7128949744634343047291331 = (792489515586805341621908 : Int) * 7128949744634343047291331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH5)) = q11EdgeS001G008082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 4 1 q11EdgeS001G008082F01LogH5 q11EdgeS001G008082F01LogH4 q11EdgeS001G008082F01LogH5_exact hBridge32
theorem q11EdgeS001G008082F01LogH3_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 3 3 = q11EdgeS001G008082F01LogH3 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH3 = N3.frac (73369922199113023363244196056487316338984855065) (513352772338606716622159789428135149470060482339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F01LogH4 = N3.frac (792489515586805341621908) (7128949744634343047291331) := rfl
  have hInt19 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7128949744634343047291331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (513352772338606716622159789428135149470060482339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42665378356852188961 : Int) * (792489515586805341621908 : Int) * (513352772338606716622159789428135149470060482339 : Int) = (33811865026349560078511852468009271833357588 : Int) * 72009593380144879265569 * 7128949744634343047291331 := rfl
  have hBridge23 : ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH4) = N3.frac (33811865026349560078511852468009271833357588) (513352772338606716622159789428135149470060482339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (513352772338606716622159789428135149470060482339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (513352772338606716622159789428135149470060482339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 513352772338606716622159789428135149470060482339 + (33811865026349560078511852468009271833357588 : Int) * 7) * (513352772338606716622159789428135149470060482339 : Int) = (73369922199113023363244196056487316338984855065 : Int) * 7 * 513352772338606716622159789428135149470060482339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH4)) = N3.frac (73369922199113023363244196056487316338984855065) (513352772338606716622159789428135149470060482339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513352772338606716622159789428135149470060482339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513352772338606716622159789428135149470060482339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73369922199113023363244196056487316338984855065 : Int) * 513352772338606716622159789428135149470060482339 = (73369922199113023363244196056487316338984855065 : Int) * 513352772338606716622159789428135149470060482339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH4)) = q11EdgeS001G008082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 3 2 q11EdgeS001G008082F01LogH4 q11EdgeS001G008082F01LogH3 q11EdgeS001G008082F01LogH4_exact hBridge32
theorem q11EdgeS001G008082F01LogH2_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 2 4 = q11EdgeS001G008082F01LogH2 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH2 = N3.frac (36981976174126345341068677904849746691272212267287170947058147104973216) (184831621983365777561664204668976919298937448640992788590276421076429455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F01LogH3 = N3.frac (73369922199113023363244196056487316338984855065) (513352772338606716622159789428135149470060482339) := rfl
  have hInt19 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513352772338606716622159789428135149470060482339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36966324396673155512332840933795383859787489728198557718055284215285891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42665378356852188961 : Int) * (73369922199113023363244196056487316338984855065 : Int) * (36966324396673155512332840933795383859787489728198557718055284215285891 : Int) = (3130355490637965747167394210872566296944507817722645800572577937465 : Int) * 72009593380144879265569 * 513352772338606716622159789428135149470060482339 := rfl
  have hBridge23 : ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH3) = N3.frac (3130355490637965747167394210872566296944507817722645800572577937465) (36966324396673155512332840933795383859787489728198557718055284215285891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36966324396673155512332840933795383859787489728198557718055284215285891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184831621983365777561664204668976919298937448640992788590276421076429455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36966324396673155512332840933795383859787489728198557718055284215285891 + (3130355490637965747167394210872566296944507817722645800572577937465 : Int) * 5) * (184831621983365777561664204668976919298937448640992788590276421076429455 : Int) = (36981976174126345341068677904849746691272212267287170947058147104973216 : Int) * 5 * 36966324396673155512332840933795383859787489728198557718055284215285891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH3)) = N3.frac (36981976174126345341068677904849746691272212267287170947058147104973216) (184831621983365777561664204668976919298937448640992788590276421076429455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184831621983365777561664204668976919298937448640992788590276421076429455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184831621983365777561664204668976919298937448640992788590276421076429455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36981976174126345341068677904849746691272212267287170947058147104973216 : Int) * 184831621983365777561664204668976919298937448640992788590276421076429455 = (36981976174126345341068677904849746691272212267287170947058147104973216 : Int) * 184831621983365777561664204668976919298937448640992788590276421076429455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH3)) = q11EdgeS001G008082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 2 3 q11EdgeS001G008082F01LogH3 q11EdgeS001G008082F01LogH2 q11EdgeS001G008082F01LogH3_exact hBridge32
theorem q11EdgeS001G008082F01LogH1_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 1 5 = q11EdgeS001G008082F01LogH1 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH1 = N3.frac (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541) (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F01LogH2 = N3.frac (36981976174126345341068677904849746691272212267287170947058147104973216) (184831621983365777561664204668976919298937448640992788590276421076429455) := rfl
  have hInt19 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184831621983365777561664204668976919298937448640992788590276421076429455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42665378356852188961 : Int) * (36981976174126345341068677904849746691272212267287170947058147104973216 : Int) * (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) = (1577850005853193493575768493510044317167265621866900204501317599863991178274085178875868576 : Int) * 72009593380144879265569 * 184831621983365777561664204668976919298937448640992788590276421076429455 := rfl
  have hBridge23 : ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH2) = N3.frac (1577850005853193493575768493510044317167265621866900204501317599863991178274085178875868576) (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 + (1577850005853193493575768493510044317167265621866900204501317599863991178274085178875868576 : Int) * 3) * (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) = (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541 : Int) * 3 * 13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH2)) = N3.frac (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541) (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541 : Int) * 13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 = (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541 : Int) * 13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH2)) = q11EdgeS001G008082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 1 4 q11EdgeS001G008082F01LogH2 q11EdgeS001G008082F01LogH1 q11EdgeS001G008082F01LogH2_exact hBridge32
theorem q11EdgeS001G008082F01LogH0_exact : hsum (q11EdgeS001G008082F01LogY ^ 2) 0 6 = q11EdgeS001G008082F01LogH0 := by
  have hBridge1 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt2 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge6 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge8 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F01LogH0 = N3.frac (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156) (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F01LogH1 = N3.frac (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541) (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895) := rfl
  have hInt19 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42665378356852188961 : Int) * (4438127830944125538716857209594159373951633338794922415477596716224307820360027015797955513541 : Int) * (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) = (189354403103306844349954497594453886716039933152425150827257700264614720384246437491778147305007836613604726220901 : Int) * 72009593380144879265569 * 13309649942814817035669844323301947988903398219519166545819286195873331487545258791857238934895 := rfl
  have hBridge23 : ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH1) = N3.frac (189354403103306844349954497594453886716039933152425150827257700264614720384246437491778147305007836613604726220901) (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 + (189354403103306844349954497594453886716039933152425150827257700264614720384246437491778147305007836613604726220901 : Int) * 1) * (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) = (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156 : Int) * 1 * 958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH1)) = N3.frac (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156) (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156 : Int) * 958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 = (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156 : Int) * 958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F01LogY ^ 2) * q11EdgeS001G008082F01LogH1)) = q11EdgeS001G008082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 0 5 q11EdgeS001G008082F01LogH1 q11EdgeS001G008082F01LogH0 q11EdgeS001G008082F01LogH1_exact hBridge32
theorem q11EdgeS001G008082F01LogP0_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F01LogP0 := by
  have hBridge1 : q11EdgeS001G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082F01LogP1_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F01LogP1 := by
  have hBridge1 : q11EdgeS001G008082F01LogP1 = N3.frac (42665378356852188961) (72009593380144879265569) := rfl
  have hBridge2 : q11EdgeS001G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt4 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge8 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge10 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42665378356852188961 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 1 * 72009593380144879265569 := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogP0 * (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42665378356852188961 : Int) * 72009593380144879265569 = (42665378356852188961 : Int) * 72009593380144879265569 := rfl
  have hBridge19 : (q11EdgeS001G008082F01LogP0 * (q11EdgeS001G008082F01LogY ^ 2)) = q11EdgeS001G008082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 0 q11EdgeS001G008082F01LogP0 q11EdgeS001G008082F01LogP1 q11EdgeS001G008082F01LogP0_exact hBridge19
theorem q11EdgeS001G008082F01LogP2_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F01LogP2 := by
  have hBridge1 : q11EdgeS001G008082F01LogP2 = N3.frac (1820334510333351191640469282257250259521) (5185381538773805218405654438668031812828893761) := rfl
  have hBridge2 : q11EdgeS001G008082F01LogP1 = N3.frac (42665378356852188961) (72009593380144879265569) := rfl
  have hBridge3 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt4 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge8 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge10 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge9.trans hBridge8
  have hInt11 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5185381538773805218405654438668031812828893761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42665378356852188961 : Int) * (42665378356852188961 : Int) * (5185381538773805218405654438668031812828893761 : Int) = (1820334510333351191640469282257250259521 : Int) * 72009593380144879265569 * 72009593380144879265569 := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogP1 * (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (1820334510333351191640469282257250259521) (5185381538773805218405654438668031812828893761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5185381538773805218405654438668031812828893761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5185381538773805218405654438668031812828893761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1820334510333351191640469282257250259521 : Int) * 5185381538773805218405654438668031812828893761 = (1820334510333351191640469282257250259521 : Int) * 5185381538773805218405654438668031812828893761 := rfl
  have hBridge19 : (q11EdgeS001G008082F01LogP1 * (q11EdgeS001G008082F01LogY ^ 2)) = q11EdgeS001G008082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 1 q11EdgeS001G008082F01LogP1 q11EdgeS001G008082F01LogP2 q11EdgeS001G008082F01LogP1_exact hBridge19
theorem q11EdgeS001G008082F01LogP3_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F01LogP3 := by
  have hBridge1 : q11EdgeS001G008082F01LogP3 = N3.frac (77665260619407689251797508564553543449841878160854181347681) (373397216128011671841745868018135190502903936648470279980356406215009) := rfl
  have hBridge2 : q11EdgeS001G008082F01LogP2 = N3.frac (1820334510333351191640469282257250259521) (5185381538773805218405654438668031812828893761) := rfl
  have hBridge3 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt4 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge8 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge10 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge9.trans hBridge8
  have hInt11 : (5185381538773805218405654438668031812828893761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373397216128011671841745868018135190502903936648470279980356406215009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1820334510333351191640469282257250259521 : Int) * (42665378356852188961 : Int) * (373397216128011671841745868018135190502903936648470279980356406215009 : Int) = (77665260619407689251797508564553543449841878160854181347681 : Int) * 5185381538773805218405654438668031812828893761 * 72009593380144879265569 := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogP2 * (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (77665260619407689251797508564553543449841878160854181347681) (373397216128011671841745868018135190502903936648470279980356406215009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373397216128011671841745868018135190502903936648470279980356406215009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373397216128011671841745868018135190502903936648470279980356406215009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77665260619407689251797508564553543449841878160854181347681 : Int) * 373397216128011671841745868018135190502903936648470279980356406215009 = (77665260619407689251797508564553543449841878160854181347681 : Int) * 373397216128011671841745868018135190502903936648470279980356406215009 := rfl
  have hBridge19 : (q11EdgeS001G008082F01LogP2 * (q11EdgeS001G008082F01LogY ^ 2)) = q11EdgeS001G008082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 2 q11EdgeS001G008082F01LogP2 q11EdgeS001G008082F01LogP3 q11EdgeS001G008082F01LogP2_exact hBridge19
theorem q11EdgeS001G008082F01LogP4_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F01LogP4 := by
  have hBridge1 : q11EdgeS001G008082F01LogP4 = N3.frac (3313617729510561456296662511143727567714004725727886181107634763867621851149441) (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121) := rfl
  have hBridge2 : q11EdgeS001G008082F01LogP3 = N3.frac (77665260619407689251797508564553543449841878160854181347681) (373397216128011671841745868018135190502903936648470279980356406215009) := rfl
  have hBridge3 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt4 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge8 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge10 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge9.trans hBridge8
  have hInt11 : (373397216128011671841745868018135190502903936648470279980356406215009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77665260619407689251797508564553543449841878160854181347681 : Int) * (42665378356852188961 : Int) * (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 : Int) = (3313617729510561456296662511143727567714004725727886181107634763867621851149441 : Int) * 373397216128011671841745868018135190502903936648470279980356406215009 * 72009593380144879265569 := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogP3 * (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (3313617729510561456296662511143727567714004725727886181107634763867621851149441) (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3313617729510561456296662511143727567714004725727886181107634763867621851149441 : Int) * 26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 = (3313617729510561456296662511143727567714004725727886181107634763867621851149441 : Int) * 26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 := rfl
  have hBridge19 : (q11EdgeS001G008082F01LogP3 * (q11EdgeS001G008082F01LogY ^ 2)) = q11EdgeS001G008082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 3 q11EdgeS001G008082F01LogP3 q11EdgeS001G008082F01LogP4 q11EdgeS001G008082F01LogP3_exact hBridge19
theorem q11EdgeS001G008082F01LogP5_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F01LogP5 := by
  have hBridge1 : q11EdgeS001G008082F01LogP5 = N3.frac (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801) (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849) := rfl
  have hBridge2 : q11EdgeS001G008082F01LogP4 = N3.frac (3313617729510561456296662511143727567714004725727886181107634763867621851149441) (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121) := rfl
  have hBridge3 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt4 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge8 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge10 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge9.trans hBridge8
  have hInt11 : (26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3313617729510561456296662511143727567714004725727886181107634763867621851149441 : Int) * (42665378356852188961 : Int) * (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 : Int) = (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801 : Int) * 26888181702656196031656251158185753512936158019230639486503608476511780782919714731024725121 * 72009593380144879265569 := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogP4 * (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801) (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801 : Int) * 1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 = (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801 : Int) * 1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 := rfl
  have hBridge19 : (q11EdgeS001G008082F01LogP4 * (q11EdgeS001G008082F01LogY ^ 2)) = q11EdgeS001G008082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 4 q11EdgeS001G008082F01LogP4 q11EdgeS001G008082F01LogP5 q11EdgeS001G008082F01LogP4_exact hBridge19
theorem q11EdgeS001G008082F01LogP6_exact : (q11EdgeS001G008082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F01LogP6 := by
  have hBridge1 : q11EdgeS001G008082F01LogP6 = N3.frac (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761) (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081) := rfl
  have hBridge2 : q11EdgeS001G008082F01LogP5 = N3.frac (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801) (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849) := rfl
  have hBridge3 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hInt4 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge8 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge10 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge9.trans hBridge8
  have hInt11 : (1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141376754159541599680950249023956302705844845740749526249428313654075177275811842769770934781520801 : Int) * (42665378356852188961 : Int) * (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 : Int) = (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761 : Int) * 1936207031139724282194702907453683818917905066475657622175107509123561469041492056753492262779203151534310584658849 * 72009593380144879265569 := rfl
  have hBridge15 : (q11EdgeS001G008082F01LogP5 * (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761) (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761 : Int) * 139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 = (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761 : Int) * 139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 := rfl
  have hBridge19 : (q11EdgeS001G008082F01LogP5 * (q11EdgeS001G008082F01LogY ^ 2)) = q11EdgeS001G008082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01LogY ^ 2) 5 q11EdgeS001G008082F01LogP5 q11EdgeS001G008082F01LogP6 q11EdgeS001G008082F01LogP5_exact hBridge19
def q11EdgeS001G008082F01LogPositive : QI := ⟨((1497478010279 : Rat) / 549755813888), ((187184751285 : Rat) / 68719476736)⟩
theorem q11EdgeS001G008082F01LogPositive_exact : logPos q11EdgeS001G008082F01LogArgument q11EdgeS001G008082F01LogK = q11EdgeS001G008082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082F01LogArgument q11EdgeS001G008082F01LogK q11EdgeS001G008082F01LogDown q11EdgeS001G008082F01LogUp q11EdgeS001G008082F01LogY q11EdgeS001G008082F01LogH0 q11EdgeS001G008082F01LogP6 q11EdgeS001G008082F01LogPositive
    q11EdgeS001G008082F01LogDown_exact q11EdgeS001G008082F01LogUp_exact q11EdgeS001G008082F01LogY_exact q11EdgeS001G008082F01LogH0_exact q11EdgeS001G008082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01LogDown = N3.frac (130907079441) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G008082F01LogUp = N3.frac (1047256635529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082F01LogY = N3.frac (-6531874031) (268346032913) := rfl
  have hBridge7 : q11EdgeS001G008082F01LogH0 = N3.frac (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156) (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255) := rfl
  have hBridge8 : q11EdgeS001G008082F01LogP6 = N3.frac (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761) (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (130907079441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130907079440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (268346032913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268346032912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6531874031 : Int) * 1 < (0 : Int) * 268346032913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6531874030 rfl
  have hBridge16 : q11EdgeS001G008082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082F01LogY) = N3.frac (6531874031) (268346032913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6531874031) (268346032913))
  have hInt18 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6531874031 : Int) * (958611834817266826530727893687167944251079047838602948127505474716427541895922814530470448223010567846097344132351156 : Int) * (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) = (-6261531749652166814613843352302541132989278976305177276194093087110560150003142737012009378960812824752486846836174742849229836 : Int) * 268346032913 * 958422480414163519686377939189573490364363007905450522976678217016162927175538568092978670075705560009483739406130255 := rfl
  have hBridge22 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0) = N3.frac (-6261531749652166814613843352302541132989278976305177276194093087110560150003142737012009378960812824752486846836174742849229836) (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6261531749652166814613843352302541132989278976305177276194093087110560150003142737012009378960812824752486846836174742849229836 : Int) * (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) = (-12523063499304333629227686704605082265978557952610354552388186174221120300006285474024018757921625649504973693672349485698459672 : Int) * 1 * 257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) = N3.frac (-12523063499304333629227686704605082265978557952610354552388186174221120300006285474024018757921625649504973693672349485698459672) (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37414274716597008148267622795862924852280980594633542220721342561975090400206578323434879452425166203881750879340049189413107039690388186859030975953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6531874031 : Int) * (6031892707080518847146003444287902287164153501873829032178627244885900881197134077576424836626851626868646129404077761 : Int) * (37414274716597008148267622795862924852280980594633542220721342561975090400206578323434879452425166203881750879340049189413107039690388186859030975953 : Int) = (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * 268346032913 * 139425481012149059778813987522669067244057934125922340315262220289289328027348739907827218837276920887907603227315123641829737041536870081 := rfl
  have hBridge32 : ((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) = N3.frac (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591) (37414274716597008148267622795862924852280980594633542220721342561975090400206578323434879452425166203881750879340049189413107039690388186859030975953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (268346032913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6531874031 : Int) * (-6531874031 : Int) * (72009593380144879265569 : Int) = (42665378356852188961 : Int) * 268346032913 * 268346032913 := rfl
  have hBridge37 : (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) = N3.frac (42665378356852188961) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082F01LogY ^ 2) = (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogY) := pow_two q11EdgeS001G008082F01LogY
  have hBridge39 : (q11EdgeS001G008082F01LogY ^ 2) = N3.frac (42665378356852188961) (72009593380144879265569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72009593380144879265569 - (42665378356852188961 : Int) * 1) * (72009593380144879265569 : Int) = (71966928001788027076608 : Int) * 1 * 72009593380144879265569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2)) = N3.frac (71966928001788027076608) (72009593380144879265569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (37414274716597008148267622795862924852280980594633542220721342561975090400206578323434879452425166203881750879340049189413107039690388186859030975953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72009593380144879265569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37392106917671886535493794276856821809139234157778410124664879809983271836218792721392666118354798557329138338001602935212201090778805455823145271296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71966928001788027076608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * 72009593380144879265569 * (37392106917671886535493794276856821809139234157778410124664879809983271836218792721392666118354798557329138338001602935212201090778805455823145271296 : Int) = (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * 37414274716597008148267622795862924852280980594633542220721342561975090400206578323434879452425166203881750879340049189413107039690388186859030975953 * (71966928001788027076608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))) = N3.frac (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591) (37392106917671886535493794276856821809139234157778410124664879809983271836218792721392666118354798557329138338001602935212201090778805455823145271296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37392106917671886535493794276856821809139234157778410124664879809983271836218792721392666118354798557329138338001602935212201090778805455823145271296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * (18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 : Int) = (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * 1 * 37392106917671886535493794276856821809139234157778410124664879809983271836218792721392666118354798557329138338001602935212201090778805455823145271296 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2)))) = N3.frac (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591) (18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G008082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G008082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047256635529 : Int) * 137438953472 - (130907079441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G008082F01LogUp - q11EdgeS001G008082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047256635528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (130907079441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1047256635528 : Int) = (1 : Int) * 1099511627776 * (130907079441 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082F01LogUp - q11EdgeS001G008082F01LogDown) / q11EdgeS001G008082F01LogDown) = N3.frac (1) (1047256635528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12523063499304333629227686704605082265978557952610354552388186174221120300006285474024018757921625649504973693672349485698459672 : Int) * 18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 - (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * 257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815) * (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 : Int) = (-50069244956458589168913926148638370171547084010781260032957407389313408532036789112526758408379532502933175551476880259166448281678847476366081216537 : Int) * 257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 * 18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) = N3.frac (-50069244956458589168913926148638370171547084010781260032957407389313408532036789112526758408379532502933175551476880259166448281678847476366081216537) (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-50069244956458589168913926148638370171547084010781260032957407389313408532036789112526758408379532502933175551476880259166448281678847476366081216537 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640) * (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 : Int) = (267118114320123089055541679445328844044593371555677584214664829063455319811540386160034931461875355870017336804102949487620702239183409786403170803355176577668924727 : Int) * 1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogK : Rat) * L2.lo)) = N3.frac (267118114320123089055541679445328844044593371555677584214664829063455319811540386160034931461875355870017336804102949487620702239183409786403170803355176577668924727) (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (342760980078658959908693114204520866583776313112968759476094731591513325165338933279432772751585653442183768098348026906111843332139050011712164986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12523063499304333629227686704605082265978557952610354552388186174221120300006285474024018757921625649504973693672349485698459672 : Int) * 18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 + (39399563331157530883679038363180704236993038892987373693821438654099293523931576272946588808186349778833411500783161032580524591 : Int) * 257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815) * (342760980078658959908693114204520866583776313112968759476094731591513325165338933279432772751585653442183768098348026906111843332139050011712164986880 : Int) = (-16689748318819529721526658060737013924780796596943794188962724370361599141905476953525278706915686370969683594192127261164924338864233254260741170509 : Int) * 257188870473778221725124697907522400391747644081675705230792755554829413508817494721979345844342252408002020126815744482195082815 * 18696053458835943267746897138428410904569617078889205062332439904991635918109396360696333059177399278664569169000801467606100545389402727911572635648 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) = N3.frac (-16689748318819529721526658060737013924780796596943794188962724370361599141905476953525278706915686370969683594192127261164924338864233254260741170509) (342760980078658959908693114204520866583776313112968759476094731591513325165338933279432772751585653442183768098348026906111843332139050011712164986880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (342760980078658959908693114204520866583776313112968759476094731591513325165338933279432772751585653442183768098348026906111843332139050011712164986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047256635528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16689748318819529721526658060737013924780796596943794188962724370361599141905476953525278706915686370969683594192127261164924338864233254260741170509 : Int) * 1047256635528 + (1 : Int) * 342760980078658959908693114204520866583776313112968759476094731591513325165338933279432772751585653442183768098348026906111843332139050011712164986880) * (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 : Int) = (-50069244955476706686731034192996421970756000153435850371674088571667916521483795602016519011890566754874452133044518738920010887553659465020057628647 : Int) * 342760980078658959908693114204520866583776313112968759476094731591513325165338933279432772751585653442183768098348026906111843332139050011712164986880 * 1047256635528 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogUp - q11EdgeS001G008082F01LogDown) / q11EdgeS001G008082F01LogDown)) = N3.frac (-50069244955476706686731034192996421970756000153435850371674088571667916521483795602016519011890566754874452133044518738920010887553659465020057628647) (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-50069244955476706686731034192996421970756000153435850371674088571667916521483795602016519011890566754874452133044518738920010887553659465020057628647 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640) * (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 : Int) = (267118114320216728666432642400478099388955191893716949988847018487493359698421845423799160215773312045574656129688447282873754246029395612344196127974056716079545033 : Int) * 1028282940235976879726079342613562599751328939338906278428284194774539975496016799838298318254756960326551304295044080718335529996417150035136494960640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogUp - q11EdgeS001G008082F01LogDown) / q11EdgeS001G008082F01LogDown)) + ((q11EdgeS001G008082F01LogK : Rat) * L2.hi)) = N3.frac (267118114320216728666432642400478099388955191893716949988847018487493359698421845423799160215773312045574656129688447282873754246029395612344196127974056716079545033) (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994956020558 : Int) * 98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 ≤ (267118114320123089055541679445328844044593371555677584214664829063455319811540386160034931461875355870017336804102949487620702239183409786403170803355176577668924727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17131321162040173912209862506003649700492969032127489101546117756634526016269878748543555160424807504482698735348699598066677985706986287354489188668318195386417152 rfl
  have hInt115 : (267118114320123089055541679445328844044593371555677584214664829063455319811540386160034931461875355870017336804102949487620702239183409786403170803355176577668924727 : Int) * 1099511627776 < ((2994956020558 : Int)+1) * 98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80933381848135233471334996675740220057286051214273942785916898255036537931027865987011933259561627463183097954165849725810230316258455419792774811331681804613582847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogK : Rat) * L2.lo))) = N3.frac (2994956020558) 1099511627776 := root129_rdn_cert (2994956020558 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994956020560 : Int)-1) * 98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 < (267118114320216728666432642400478099388955191893716949988847018487493359698421845423799160215773312045574656129688447282873754246029395612344196127974056716079545033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22024459146898702992938028037792283726839583523447586025720240714411645524613824292553966326978168202350107163776528153403140895582106230350932994765632331325636607 rfl
  have hInt119 : (267118114320216728666432642400478099388955191893716949988847018487493359698421845423799160215773312045574656129688447282873754246029395612344196127974056716079545033 : Int) * 1099511627776 ≤ (2994956020560 : Int) * 98064703010175407383544859181743869757779020246401431887463016011671063947297744735555488419986434967665796689514549323876908301965441707147264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76040243863276704390606831143951586030939436722953845861742775297259418422683920443001522093008266765315689525738021170473767406383335476796331005234367668674363392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogUp - q11EdgeS001G008082F01LogDown) / q11EdgeS001G008082F01LogDown)) + ((q11EdgeS001G008082F01LogK : Rat) * L2.hi))) = N3.frac (2994956020560) 1099511627776 := root129_rup_cert (2994956020560 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082F01LogPositive.lo = N3.frac (1497478010279) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G008082F01LogPositive.hi = N3.frac (187184751285) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994956020558 : Int) * 549755813888 = (1497478010279 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogK : Rat) * L2.lo))) = q11EdgeS001G008082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994956020560 : Int) * 68719476736 = (187184751285 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082F01LogY * q11EdgeS001G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F01LogY) * q11EdgeS001G008082F01LogP6) / ((1 : Rat) - (q11EdgeS001G008082F01LogY ^ 2))))) + ((q11EdgeS001G008082F01LogUp - q11EdgeS001G008082F01LogDown) / q11EdgeS001G008082F01LogDown)) + ((q11EdgeS001G008082F01LogK : Rat) * L2.hi))) = q11EdgeS001G008082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082F01LogValue : QI := ⟨((1497478010279 : Rat) / 549755813888), ((187184751285 : Rat) / 68719476736)⟩
theorem q11EdgeS001G008082F01LogValue_exact : logI q11EdgeS001G008082F01LogArgument = q11EdgeS001G008082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082F01LogArgument q11EdgeS001G008082F01LogK q11EdgeS001G008082F01LogPositive q11EdgeS001G008082F01LogValue q11EdgeS001G008082F01LogK_exact q11EdgeS001G008082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01LogArgument = N3.frac (23877865740268217499353095800615475025241401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (23877865740268217499353095800615475025241401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23877865740268217499353095800615475025241400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F01LogPositive.lo = N3.frac (1497478010279) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G008082F01LogPositive.hi = N3.frac (187184751285) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G008082F01LogValue.lo = N3.frac (1497478010279) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G008082F01LogValue.hi = N3.frac (187184751285) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497478010279 : Int) * 549755813888 = (1497478010279 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G008082F01LogPositive.lo = q11EdgeS001G008082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187184751285 : Int) * 68719476736 = (187184751285 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G008082F01LogPositive.hi = q11EdgeS001G008082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082F01AtanMagnitude : Rat := ((4885336918342654030549 : Rat) / 106531378225000000000)
def q11EdgeS001G008082F01AtanReduced : Rat := ((106531378225000000000 : Rat) / 4885336918342654030549)
def q11EdgeS001G008082F01AtanRatio : Rat := ((106531378225000000000 : Rat) / 4885336918342654030549)
def q11EdgeS001G008082F01AtanDown : Rat := ((2997042247 : Rat) / 137438953472)
def q11EdgeS001G008082F01AtanUp : Rat := ((23976337977 : Rat) / 1099511627776)
def q11EdgeS001G008082F01AtanIndex : Nat := 0
theorem q11EdgeS001G008082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082F01AtanArgument = q11EdgeS001G008082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082F01AtanArgument = N3.frac (4885336918342654030549) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (4885336918342654030549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4885336918342654030549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082F01AtanMagnitude = N3.frac (4885336918342654030549) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4885336918342654030549 : Int) * 106531378225000000000 = (4885336918342654030549 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082F01AtanArgument = q11EdgeS001G008082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082F01AtanMagnitude = q11EdgeS001G008082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G008082F01AtanMagnitude = N3.frac (4885336918342654030549) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (4885336918342654030549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4778805540117654030548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (4885336918342654030549 : Int) = (106531378225000000000 : Int) * 1 * (4885336918342654030549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082F01AtanMagnitude) = N3.frac (106531378225000000000) (4885336918342654030549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082F01AtanReduced = N3.frac (106531378225000000000) (4885336918342654030549) := rfl
  have hInt14 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 4885336918342654030549 = (106531378225000000000 : Int) * 4885336918342654030549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082F01AtanMagnitude) = q11EdgeS001G008082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082F01AtanIndex_exact : atIdx q11EdgeS001G008082F01AtanReduced = q11EdgeS001G008082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G008082F01AtanReduced = N3.frac (106531378225000000000) (4885336918342654030549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4885336918342654030549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4885336918342654030548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 4885336918342654030549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4033085892542654030548 rfl
  have hBridge13 : q11EdgeS001G008082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082F01AtanIndex]
theorem q11EdgeS001G008082F01AtanRatio_exact : (q11EdgeS001G008082F01AtanReduced - (q11EdgeS001G008082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082F01AtanReduced * ((q11EdgeS001G008082F01AtanIndex : Rat) / 4)) = q11EdgeS001G008082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G008082F01AtanReduced = N3.frac (106531378225000000000) (4885336918342654030549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 4885336918342654030549) * (4885336918342654030549 : Int) = (106531378225000000000 : Int) * 4885336918342654030549 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082F01AtanReduced - ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (4885336918342654030549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4885336918342654030549 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082F01AtanReduced * ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082F01AtanReduced * ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (4885336918342654030549 : Int) = (106531378225000000000 : Int) * 4885336918342654030549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F01AtanReduced - ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F01AtanReduced * ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (4885336918342654030549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082F01AtanRatio = N3.frac (106531378225000000000) (4885336918342654030549) := rfl
  have hInt35 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4885336918342654030549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 4885336918342654030549 = (106531378225000000000 : Int) * 4885336918342654030549 := rfl
  have hBridge38 : ((q11EdgeS001G008082F01AtanReduced - ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F01AtanReduced * ((q11EdgeS001G008082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082F01AtanDown_exact : rdn q11EdgeS001G008082F01AtanRatio = q11EdgeS001G008082F01AtanDown := by
  have hBridge1 : q11EdgeS001G008082F01AtanRatio = N3.frac (106531378225000000000) (4885336918342654030549) := rfl
  have hInt2 : 0 < (4885336918342654030549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23976337976 : Int) * 4885336918342654030549 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576684764318547171176 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((23976337976 : Int)+1) * 4885336918342654030549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4308652154024106859372 rfl
  have hBridge5 : (rdn q11EdgeS001G008082F01AtanRatio) = N3.frac (23976337976) 1099511627776 := root129_rdn_cert (23976337976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23976337976 : Int) * 137438953472 = (2997042247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082F01AtanRatio) = q11EdgeS001G008082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082F01AtanUp_exact : rup q11EdgeS001G008082F01AtanRatio = q11EdgeS001G008082F01AtanUp := by
  have hBridge1 : q11EdgeS001G008082F01AtanRatio = N3.frac (106531378225000000000) (4885336918342654030549) := rfl
  have hInt2 : 0 < (4885336918342654030549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23976337977 : Int)-1) * 4885336918342654030549 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576684764318547171175 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (23976337977 : Int) * 4885336918342654030549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308652154024106859373 rfl
  have hBridge5 : (rup q11EdgeS001G008082F01AtanRatio) = N3.frac (23976337977) 1099511627776 := root129_rup_cert (23976337977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F01AtanUp = N3.frac (23976337977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23976337977 : Int) * 1099511627776 = (23976337977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082F01AtanRatio) = q11EdgeS001G008082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082F01AtanH0 : Rat := ((8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G008082F01AtanH1 : Rat := ((147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G008082F01AtanH2 : Rat := ((4669224882364776016858839567929554198025330327522933283525341113528597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G008082F01AtanH3 : Rat := ((35311320876875905610579282244518281458433312735 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G008082F01AtanH4 : Rat := ((207703284886191664121543 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G008082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F01AtanP1 : Rat := ((8982262230302809009 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G008082F01AtanP2 : Rat := ((80681034773924392748980553435931562081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G008082F01AtanP3 : Rat := ((724698211351568606049840480541310382091272481935569587729 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G008082F01AtanP4 : Rat := ((6509429372191197088578672686084725800286103207490693569198748404380757050561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G008082F01AtanP5 : Rat := ((58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G008082F01AtanP6 : Rat := ((525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G008082F01AtanH6_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 6 0 = q11EdgeS001G008082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082F01AtanH5_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 5 1 = q11EdgeS001G008082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8982262230302809009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH6)) = q11EdgeS001G008082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F01AtanDown ^ 2) 5 0 q11EdgeS001G008082F01AtanH6 q11EdgeS001G008082F01AtanH5 q11EdgeS001G008082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c98fbbf437dd9c73 : q11EdgeS001G008082F01AtanH4 = N3.frac (207703284886191664121543) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanH4_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 4 2 = q11EdgeS001G008082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH4 = N3.frac (207703284886191664121543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c98fbbf437dd9c73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8982262230302809009 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-8982262230302809009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH5) = N3.frac (-8982262230302809009) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-8982262230302809009 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207703284886191664121543 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH5)) = N3.frac (207703284886191664121543) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207703284886191664121543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207703284886191664121543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH5)) = q11EdgeS001G008082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F01AtanDown ^ 2) 4 1 q11EdgeS001G008082F01AtanH5 q11EdgeS001G008082F01AtanH4 q11EdgeS001G008082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ca6ff3463fb3fb8 : q11EdgeS001G008082F01AtanH3 = N3.frac (35311320876875905610579282244518281458433312735) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanH3_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 3 3 = q11EdgeS001G008082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH3 = N3.frac (35311320876875905610579282244518281458433312735) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0ca6ff3463fb3fb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F01AtanH4 = N3.frac (207703284886191664121543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c98fbbf437dd9c73
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8982262230302809009 : Int) * (207703284886191664121543 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-1865645370943063659042214193817595291380887 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH4) = N3.frac (-1865645370943063659042214193817595291380887) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-1865645370943063659042214193817595291380887 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35311320876875905610579282244518281458433312735 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH4)) = N3.frac (35311320876875905610579282244518281458433312735) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35311320876875905610579282244518281458433312735 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35311320876875905610579282244518281458433312735 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH4)) = q11EdgeS001G008082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F01AtanDown ^ 2) 3 2 q11EdgeS001G008082F01AtanH4 q11EdgeS001G008082F01AtanH3 q11EdgeS001G008082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41574fed973a6308 : q11EdgeS001G008082F01AtanH2 = N3.frac (4669224882364776016858839567929554198025330327522933283525341113528597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanH2_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 2 4 = q11EdgeS001G008082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH2 = N3.frac (4669224882364776016858839567929554198025330327522933283525341113528597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_41574fed973a6308
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F01AtanH3 = N3.frac (35311320876875905610579282244518281458433312735) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0ca6ff3463fb3fb8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8982262230302809009 : Int) * (35311320876875905610579282244518281458433312735 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-317175543814465513444159179319363236460988736444179765171872429615 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH3) = N3.frac (-317175543814465513444159179319363236460988736444179765171872429615) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-317175543814465513444159179319363236460988736444179765171872429615 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4669224882364776016858839567929554198025330327522933283525341113528597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH3)) = N3.frac (4669224882364776016858839567929554198025330327522933283525341113528597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4669224882364776016858839567929554198025330327522933283525341113528597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4669224882364776016858839567929554198025330327522933283525341113528597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH3)) = q11EdgeS001G008082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F01AtanDown ^ 2) 2 3 q11EdgeS001G008082F01AtanH3 q11EdgeS001G008082F01AtanH2 q11EdgeS001G008082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_538ba5c80cad081d : q11EdgeS001G008082F01AtanH1 = N3.frac (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanH1_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 1 5 = q11EdgeS001G008082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH1 = N3.frac (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_538ba5c80cad081d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F01AtanH2 = N3.frac (4669224882364776016858839567929554198025330327522933283525341113528597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_41574fed973a6308
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8982262230302809009 : Int) * (4669224882364776016858839567929554198025330327522933283525341113528597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-41940202305655204058068017294815146476115601672698613124794417584271483426965860950730373 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH2) = N3.frac (-41940202305655204058068017294815146476115601672698613124794417584271483426965860950730373) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-41940202305655204058068017294815146476115601672698613124794417584271483426965860950730373 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH2)) = N3.frac (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH2)) = q11EdgeS001G008082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F01AtanDown ^ 2) 1 4 q11EdgeS001G008082F01AtanH2 q11EdgeS001G008082F01AtanH1 q11EdgeS001G008082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84230f02ad233b09 : q11EdgeS001G008082F01AtanH0 = N3.frac (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanH0_exact : hsum (-q11EdgeS001G008082F01AtanDown ^ 2) 0 6 = q11EdgeS001G008082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge8 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (-8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F01AtanH0 = N3.frac (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_84230f02ad233b09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F01AtanH1 = N3.frac (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_538ba5c80cad081d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8982262230302809009 : Int) * (147006594339340059148445355114757170854426759066087074479671594270185128593238902616663267707 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-1320451779939700937563407249490962773260327006442696653165834656547866841777147665376158874354564117591058372363 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH1) = N3.frac (-1320451779939700937563407249490962773260327006442696653165834656547866841777147665376158874354564117591058372363) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-1320451779939700937563407249490962773260327006442696653165834656547866841777147665376158874354564117591058372363 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH1)) = N3.frac (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F01AtanDown ^ 2)) * q11EdgeS001G008082F01AtanH1)) = q11EdgeS001G008082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F01AtanDown ^ 2) 0 5 q11EdgeS001G008082F01AtanH1 q11EdgeS001G008082F01AtanH0 q11EdgeS001G008082F01AtanH1_exact hBridge33
theorem q11EdgeS001G008082F01AtanP0_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b6532f1b31ed04f : q11EdgeS001G008082F01AtanP1 = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanP1_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP1 = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0b6532f1b31ed04f
  have hBridge2 : q11EdgeS001G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge10 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8982262230302809009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01AtanP0 * (q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8982262230302809009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (8982262230302809009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F01AtanP0 * (q11EdgeS001G008082F01AtanDown ^ 2)) = q11EdgeS001G008082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01AtanDown ^ 2) 0 q11EdgeS001G008082F01AtanP0 q11EdgeS001G008082F01AtanP1 q11EdgeS001G008082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1da4addac8398f82 : q11EdgeS001G008082F01AtanP2 = N3.frac (80681034773924392748980553435931562081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanP2_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP2 = N3.frac (80681034773924392748980553435931562081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1da4addac8398f82
  have hBridge2 : q11EdgeS001G008082F01AtanP1 = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0b6532f1b31ed04f
  have hBridge3 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge10 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8982262230302809009 : Int) * (8982262230302809009 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (80681034773924392748980553435931562081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01AtanP1 * (q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (80681034773924392748980553435931562081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80681034773924392748980553435931562081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (80681034773924392748980553435931562081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F01AtanP1 * (q11EdgeS001G008082F01AtanDown ^ 2)) = q11EdgeS001G008082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01AtanDown ^ 2) 1 q11EdgeS001G008082F01AtanP1 q11EdgeS001G008082F01AtanP2 q11EdgeS001G008082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f254048fcd46a73f : q11EdgeS001G008082F01AtanP3 = N3.frac (724698211351568606049840480541310382091272481935569587729) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanP3_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP3 = N3.frac (724698211351568606049840480541310382091272481935569587729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f254048fcd46a73f
  have hBridge2 : q11EdgeS001G008082F01AtanP2 = N3.frac (80681034773924392748980553435931562081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1da4addac8398f82
  have hBridge3 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge10 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80681034773924392748980553435931562081 : Int) * (8982262230302809009 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (724698211351568606049840480541310382091272481935569587729 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01AtanP2 * (q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (724698211351568606049840480541310382091272481935569587729) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (724698211351568606049840480541310382091272481935569587729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (724698211351568606049840480541310382091272481935569587729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F01AtanP2 * (q11EdgeS001G008082F01AtanDown ^ 2)) = q11EdgeS001G008082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01AtanDown ^ 2) 2 q11EdgeS001G008082F01AtanP2 q11EdgeS001G008082F01AtanP3 q11EdgeS001G008082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_698de5c28517edaf : q11EdgeS001G008082F01AtanP4 = N3.frac (6509429372191197088578672686084725800286103207490693569198748404380757050561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanP4_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP4 = N3.frac (6509429372191197088578672686084725800286103207490693569198748404380757050561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_698de5c28517edaf
  have hBridge2 : q11EdgeS001G008082F01AtanP3 = N3.frac (724698211351568606049840480541310382091272481935569587729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f254048fcd46a73f
  have hBridge3 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge10 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (724698211351568606049840480541310382091272481935569587729 : Int) * (8982262230302809009 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (6509429372191197088578672686084725800286103207490693569198748404380757050561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01AtanP3 * (q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (6509429372191197088578672686084725800286103207490693569198748404380757050561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6509429372191197088578672686084725800286103207490693569198748404380757050561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (6509429372191197088578672686084725800286103207490693569198748404380757050561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F01AtanP3 * (q11EdgeS001G008082F01AtanDown ^ 2)) = q11EdgeS001G008082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01AtanDown ^ 2) 3 q11EdgeS001G008082F01AtanP3 q11EdgeS001G008082F01AtanP4 q11EdgeS001G008082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c417abf78730c5e : q11EdgeS001G008082F01AtanP5 = N3.frac (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanP5_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP5 = N3.frac (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6c417abf78730c5e
  have hBridge2 : q11EdgeS001G008082F01AtanP4 = N3.frac (6509429372191197088578672686084725800286103207490693569198748404380757050561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_698de5c28517edaf
  have hBridge3 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge10 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6509429372191197088578672686084725800286103207490693569198748404380757050561 : Int) * (8982262230302809009 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01AtanP4 * (q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F01AtanP4 * (q11EdgeS001G008082F01AtanDown ^ 2)) = q11EdgeS001G008082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01AtanDown ^ 2) 4 q11EdgeS001G008082F01AtanP4 q11EdgeS001G008082F01AtanP5 q11EdgeS001G008082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f99e4ea7193bfd58 : q11EdgeS001G008082F01AtanP6 = N3.frac (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanP6_exact : (q11EdgeS001G008082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G008082F01AtanP6 = N3.frac (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f99e4ea7193bfd58
  have hBridge2 : q11EdgeS001G008082F01AtanP5 = N3.frac (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6c417abf78730c5e
  have hBridge3 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2997042247 : Int) * (2997042247 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8982262230302809009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F01AtanDown ^ 2) = (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanDown) := pow_two q11EdgeS001G008082F01AtanDown
  have hBridge10 : (q11EdgeS001G008082F01AtanDown ^ 2) = N3.frac (8982262230302809009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58469401590656715804574884600667672230425071944146876751849787452353786522431138912180139304049 : Int) * (8982262230302809009 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F01AtanP5 * (q11EdgeS001G008082F01AtanDown ^ 2)) = N3.frac (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F01AtanP5 * (q11EdgeS001G008082F01AtanDown ^ 2)) = q11EdgeS001G008082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F01AtanDown ^ 2) 5 q11EdgeS001G008082F01AtanP5 q11EdgeS001G008082F01AtanP6 q11EdgeS001G008082F01AtanP5_exact hBridge19
def q11EdgeS001G008082F01AtanSeries : QI := ⟨((6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Rat) / (45045 * 2 ^ 481)), ((6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G008082F01AtanShifted : QI := ⟨((6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Rat) / (45045 * 2 ^ 481)), ((6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G008082F01AtanPositive : QI := ⟨((8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G008082F01AtanValue : QI := ⟨((1703136287503 : Rat) / 1099511627776), ((1703136287505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_580e650fdeb14dc8 : q11EdgeS001G008082F01AtanSeries.lo = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10c2ccc5125fafaa : q11EdgeS001G008082F01AtanSeries.hi = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanSeries_exact : atser q11EdgeS001G008082F01AtanRatio = q11EdgeS001G008082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082F01AtanRatio q11EdgeS001G008082F01AtanDown q11EdgeS001G008082F01AtanUp q11EdgeS001G008082F01AtanH0 q11EdgeS001G008082F01AtanP6 q11EdgeS001G008082F01AtanSeries
    q11EdgeS001G008082F01AtanDown_exact q11EdgeS001G008082F01AtanUp_exact q11EdgeS001G008082F01AtanH0_exact q11EdgeS001G008082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01AtanDown = N3.frac (2997042247) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G008082F01AtanUp = N3.frac (23976337977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082F01AtanH0 = N3.frac (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_84230f02ad233b09
  have hBridge7 : q11EdgeS001G008082F01AtanP6 = N3.frac (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f99e4ea7193bfd58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2997042247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2997042247 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2997042247 : Int) * (8331684398714864404930776067054563104280041465728101535795615698895174907708871947094782079234546357232199346071797 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (24970410131619241128454050983459030477654750791698922917885043006965270422857815202156210804724436854504855428902949104207859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanH0) = N3.frac (24970410131619241128454050983459030477654750791698922917885043006965270422857815202156210804724436854504855428902949104207859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2997042247 : Int) * (525187497536162800819766830927163823529584519135374996304766247566478114333224151641013881671636424781411027377441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) = N3.frac (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) / (13 : Rat)) = N3.frac (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((24970410131619241128454050983459030477654750791698922917885043006965270422857815202156210804724436854504855428902949104207859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanH0) - ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) / (13 : Rat))) = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((24970410131619241128454050983459030477654750791698922917885043006965270422857815202156210804724436854504855428902949104207859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1574009117712088324326687424978016159008217458205898776112853331416395849657569018188852981283353346693926589321864291749927 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6131810249191500138011808296104295925722850308572264832651050695802683134053688197932313976495770124778971619498826824247146945012085912039510613983 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanH0) + ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) / (13 : Rat))) = N3.frac (6131810249191500138011808296104295925722850308572264832651050695802683134053688197932313976495770124778971619498826824247146945012085912039510613983) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23976337977 : Int) * 137438953472 - (2997042247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G008082F01AtanUp - q11EdgeS001G008082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6131810249191500138011808296104295925722850308572264832651050695802683134053688197932313976495770124778971619498826824247146945012085912039510613983 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanH0) + ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F01AtanUp - q11EdgeS001G008082F01AtanDown)) = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082F01AtanSeries.lo = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_580e650fdeb14dc8
  have hBridge52 : q11EdgeS001G008082F01AtanSeries.hi = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_10c2ccc5125fafaa
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanH0) - ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) / (13 : Rat))) = q11EdgeS001G008082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanH0) + ((q11EdgeS001G008082F01AtanDown * q11EdgeS001G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F01AtanUp - q11EdgeS001G008082F01AtanDown)) = q11EdgeS001G008082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a1f205b048dec36b : q11EdgeS001G008082F01AtanShifted.lo = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7b9d8b697eda501 : q11EdgeS001G008082F01AtanShifted.hi = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanShifted_exact : atanS q11EdgeS001G008082F01AtanReduced = q11EdgeS001G008082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082F01AtanReduced q11EdgeS001G008082F01AtanRatio q11EdgeS001G008082F01AtanIndex q11EdgeS001G008082F01AtanSeries q11EdgeS001G008082F01AtanShifted
    q11EdgeS001G008082F01AtanIndex_exact q11EdgeS001G008082F01AtanRatio_exact q11EdgeS001G008082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01AtanSeries.lo = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_580e650fdeb14dc8
  have hBridge5 : q11EdgeS001G008082F01AtanSeries.hi = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_10c2ccc5125fafaa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082F01AtanSeries.lo) = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082F01AtanSeries.hi) = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082F01AtanShifted.lo = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a1f205b048dec36b
  have hBridge17 : q11EdgeS001G008082F01AtanShifted.hi = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c7b9d8b697eda501
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082F01AtanSeries.lo) = q11EdgeS001G008082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082F01AtanSeries.hi) = q11EdgeS001G008082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ac585ca320bcb97a : q11EdgeS001G008082F01AtanPositive.lo = N3.frac (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56a7d5cfad0dea09 : q11EdgeS001G008082F01AtanPositive.hi = N3.frac (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F01AtanPositive_exact : atanP q11EdgeS001G008082F01AtanMagnitude = q11EdgeS001G008082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082F01AtanMagnitude q11EdgeS001G008082F01AtanReduced q11EdgeS001G008082F01AtanShifted q11EdgeS001G008082F01AtanPositive
    q11EdgeS001G008082F01AtanReduced_exact q11EdgeS001G008082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01AtanMagnitude = N3.frac (4885336918342654030549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (4885336918342654030549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4778805540117654030548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082F01AtanShifted.lo = N3.frac (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a1f205b048dec36b
  have hBridge24 : q11EdgeS001G008082F01AtanShifted.hi = N3.frac (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c7b9d8b697eda501
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (6131810249447284906260992767860501323584687529275075575558552586625962243601281141159407800372553530086795680519799853823352101145023928682955513823 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F01AtanShifted.hi) = N3.frac (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (6131810249191500138000900412918551153635266364717167180669123748817316255535226124345598353257643171482922868338533185554558033748085392497683619873 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F01AtanShifted.lo) = N3.frac (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082F01AtanPositive.lo = N3.frac (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac585ca320bcb97a
  have hBridge46 : q11EdgeS001G008082F01AtanPositive.hi = N3.frac (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_56a7d5cfad0dea09
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F01AtanShifted.hi) = q11EdgeS001G008082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F01AtanShifted.lo) = q11EdgeS001G008082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082F01AtanValue_exact : atanI q11EdgeS001G008082F01AtanArgument = q11EdgeS001G008082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082F01AtanArgument q11EdgeS001G008082F01AtanMagnitude q11EdgeS001G008082F01AtanPositive q11EdgeS001G008082F01AtanValue
    q11EdgeS001G008082F01AtanMagnitude_exact q11EdgeS001G008082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01AtanArgument = N3.frac (4885336918342654030549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (4885336918342654030549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4885336918342654030549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F01AtanPositive.lo = N3.frac (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac585ca320bcb97a
  have hBridge10 : q11EdgeS001G008082F01AtanPositive.hi = N3.frac (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_56a7d5cfad0dea09
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703136287503 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1919795094348419603601164478197630499985590814889698718690655116603634892939526785543762403446252951449971660923424692132361908831758581638986297393967892858404864 rfl
  have hInt13 : (8309103404919105785331191251402849522541319292357755139365304088576129981413897914140757198043762334043444655480204023418662637711975499716562202205929367389575389 : Int) * 1099511627776 < ((1703136287503 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3444400288684717529523532147169846010727818736209835334747559194855901467806335883764678316634885500732584648294553263812670365966579004253570502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G008082F01AtanPositive.lo) = N3.frac (1703136287503) 1099511627776 := root129_rdn_cert (1703136287503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703136287505 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1919795124067150480525016787876664908941489087701447518735187005246104573582874584404319631976785519147163462410165033788762764135612489378615003411404597911093247 rfl
  have hInt17 : (8309103404923984492638363721294050329551498080289545303498640820890660969019385017970657141335736855340652768126425501436045032665142006473698097641162205221381923 : Int) * 1099511627776 ≤ (1703136287505 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3444400258965986652599679837490811601771920463398086534703027306213431787162988084904121088104352933035392846807812922156269510662725096513941796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G008082F01AtanPositive.hi) = N3.frac (1703136287505) 1099511627776 := root129_rup_cert (1703136287505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082F01AtanValue.lo = N3.frac (1703136287503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082F01AtanValue.hi = N3.frac (1703136287505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703136287503 : Int) * 1099511627776 = (1703136287503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082F01AtanPositive.lo) = q11EdgeS001G008082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703136287505 : Int) * 1099511627776 = (1703136287505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082F01AtanPositive.hi) = q11EdgeS001G008082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082F01 : EV := ⟨⟨((1698157827189 : Rat) / 1099511627776), ((849078913597 : Rat) / 549755813888)⟩, ⟨((1497478010279 : Rat) / 1099511627776), ((187184751285 : Rat) / 137438953472)⟩, ⟨((1703136287503 : Rat) / 1099511627776), ((1703136287505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082F01AtU_exact : edge q11EdgeS001G008082F01U q11EdgeS001G008082Y = q11EdgeS001G008082F01 := by
  refine q11Edge082_exact q11EdgeS001G008082F01U q11EdgeS001G008082Y q11EdgeS001G008082F01LogArgument q11EdgeS001G008082F01AtanArgument q11EdgeS001G008082F01LogValue q11EdgeS001G008082F01AtanValue q11EdgeS001G008082F01
    q11EdgeS001G008082F01LogArgument_exact q11EdgeS001G008082F01AtanArgument_exact q11EdgeS001G008082F01LogValue_exact q11EdgeS001G008082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F01U = N3.frac (4885336918342654030549) (1251731307114131005000) := rfl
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
  have hInt17 : 0 < (1251731307114131005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251731307114131004999 rfl
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (4885336918342654030549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4885336918342654030549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082F01LogValue.lo = N3.frac (1497478010279) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G008082F01LogValue.hi = N3.frac (187184751285) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497478010279 : Int) * (1099511627776 : Int) = (1497478010279 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) = N3.frac (1497478010279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (187184751285 : Int) * (137438953472 : Int) = (187184751285 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) = N3.frac (187184751285) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082F01AtanValue.lo = N3.frac (1703136287503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082F01AtanValue.hi = N3.frac (1703136287505) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497478010279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397966382503 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) - (1 : Rat)) = N3.frac (397966382503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4885336918342654030549 : Int) * (397966382503 : Int) * (1376293127023238350319260794880000 : Int) = (1944199860701179930741657981084147 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) - (1 : Rat))) = N3.frac (1944199860701179930741657981084147) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1703136287503 : Int) * (4300916021947619844747689984 : Int) = (566992050039701355694296875 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.lo) = N3.frac (566992050039701355694296875) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1944199860701179930741657981084147 : Int) * 4300916021947619844747689984 + (566992050039701355694296875 : Int) * 1376293127023238350319260794880000) * (1376293127023238350319260794880000 : Int) = (2125637316713884364563832981084147 : Int) * 1376293127023238350319260794880000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.lo)) = N3.frac (2125637316713884364563832981084147) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((187184751285 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49745797813 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) - (1 : Rat)) = N3.frac (49745797813) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172036640877904793789907599360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4885336918342654030549 : Int) * (49745797813 : Int) * (172036640877904793789907599360000 : Int) = (243024982588258158457500079389337 : Int) * 1251731307114131005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) - (1 : Rat))) = N3.frac (243024982588258158457500079389337) (172036640877904793789907599360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1703136287505 : Int) * (4300916021947619844747689984 : Int) = (566992050040367176808203125 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.hi) = N3.frac (566992050040367176808203125) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172036640877904793789907599360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172036640877904793789907599360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((243024982588258158457500079389337 : Int) * 4300916021947619844747689984 + (566992050040367176808203125 : Int) * 172036640877904793789907599360000) * (172036640877904793789907599360000 : Int) = (265704664589872845529828204389337 : Int) * 172036640877904793789907599360000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.hi)) = N3.frac (265704664589872845529828204389337) (172036640877904793789907599360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376293127023238350319260794880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1698157827189 : Int) * 1376293127023238350319260794880000 ≤ (2125637316713884364563832981084147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555032452802697399571269206147072 rfl
  have hInt80 : (2125637316713884364563832981084147 : Int) * 1099511627776 < ((1698157827189 : Int)+1) * 1376293127023238350319260794880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821260674220540950747991588732927 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.lo))) = N3.frac (1698157827189) 1099511627776 := root129_rdn_cert (1698157827189 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172036640877904793789907599360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1698157827194 : Int)-1) * 172036640877904793789907599360000 < (265704664589872845529828204389337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81951208774205508338795530944511 rfl
  have hInt84 : (265704664589872845529828204389337 : Int) * 1099511627776 ≤ (1698157827194 : Int) * 172036640877904793789907599360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90085432103699285451112068415488 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.hi))) = N3.frac (1698157827194) 1099511627776 := root129_rup_cert (1698157827194 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082F01.g.lo = N3.frac (1698157827189) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1698157827189 : Int) * 1099511627776 = (1698157827189 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.lo))) = q11EdgeS001G008082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082F01.g.hi = N3.frac (849078913597) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1698157827194 : Int) * 549755813888 = (849078913597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F01AtanValue.hi))) = q11EdgeS001G008082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082F01.l.lo = N3.frac (1497478010279) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497478010279 : Int) * 1099511627776 = (1497478010279 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.lo) = q11EdgeS001G008082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082F01.l.hi = N3.frac (187184751285) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (187184751285 : Int) * 137438953472 = (187184751285 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F01LogValue.hi) = q11EdgeS001G008082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082F01.a.lo = N3.frac (1703136287503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703136287503 : Int) * 1099511627776 = (1703136287503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082F01AtanValue.lo = q11EdgeS001G008082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082F01.a.hi = N3.frac (1703136287505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703136287505 : Int) * 1099511627776 = (1703136287505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082F01AtanValue.hi = q11EdgeS001G008082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082F01_exact : edge (q11EdgeS001G008082X + frequencyEdge 1) q11EdgeS001G008082Y = q11EdgeS001G008082F01 := by
  rw [q11EdgeS001G008082F01U_exact]
  exact q11EdgeS001G008082F01AtU_exact

end Li2Lean.P0.Q11Data
end
