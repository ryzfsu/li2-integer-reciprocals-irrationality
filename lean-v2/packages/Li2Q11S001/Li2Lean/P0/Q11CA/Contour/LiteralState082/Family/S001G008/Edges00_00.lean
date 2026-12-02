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
def q11EdgeS001G008082P00U : Rat := ((2694807130892924771799 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082P00LogArgument : Rat := ((7273334407257874988143075901832296225696401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082P00AtanArgument : Rat := ((2694807130892924771799 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082P00U_exact : q11EdgeS001G008082X - pinnedEdge 0 = q11EdgeS001G008082P00U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (8 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (2694807130892924771799 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 0) = N3.frac (2694807130892924771799) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P00U = N3.frac (2694807130892924771799) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2694807130892924771799 : Int) * 1251731307114131005000 = (2694807130892924771799 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 0) = q11EdgeS001G008082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P00LogArgument_exact : q11EdgeS001G008082P00U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P00LogArgument := by
  have hBridge1 : q11EdgeS001G008082P00U = N3.frac (2694807130892924771799) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2694807130892924771799 : Int) * (2694807130892924771799 : Int) * (1566831265209650953128772956302310025000000 : Int) = (7261985472711356983992450901832296225696401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082P00U * q11EdgeS001G008082P00U) = N3.frac (7261985472711356983992450901832296225696401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00U ^ 2) = (q11EdgeS001G008082P00U * q11EdgeS001G008082P00U) := pow_two q11EdgeS001G008082P00U
  have hBridge8 : (q11EdgeS001G008082P00U ^ 2) = N3.frac (7261985472711356983992450901832296225696401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7261985472711356983992450901832296225696401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (7273334407257874988143075901832296225696401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P00U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (7273334407257874988143075901832296225696401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P00LogArgument = N3.frac (7273334407257874988143075901832296225696401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7273334407257874988143075901832296225696401 : Int) * 1566831265209650953128772956302310025000000 = (7273334407257874988143075901832296225696401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P00U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P00AtanArgument_exact : q11EdgeS001G008082P00U / q11EdgeS001G008082Y = q11EdgeS001G008082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P00U = N3.frac (2694807130892924771799) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2694807130892924771799 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (2694807130892924771799 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P00U / q11EdgeS001G008082Y) = N3.frac (2694807130892924771799) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P00AtanArgument = N3.frac (2694807130892924771799) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2694807130892924771799 : Int) * 106531378225000000000 = (2694807130892924771799 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P00U / q11EdgeS001G008082Y) = q11EdgeS001G008082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P00LogK : Int := 2
def q11EdgeS001G008082P00LogDown : Rat := ((638000716083 : Rat) / 549755813888)
def q11EdgeS001G008082P00LogUp : Rat := ((1276001432167 : Rat) / 1099511627776)
def q11EdgeS001G008082P00LogY : Rat := ((88244902195 : Rat) / 1187756529971)
theorem q11EdgeS001G008082P00LogK_exact : logRed q11EdgeS001G008082P00LogArgument = q11EdgeS001G008082P00LogK := by
  have hBridge1 : q11EdgeS001G008082P00LogArgument = N3.frac (7273334407257874988143075901832296225696401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-436339541607058429840697050609489121736399 : Int) * 7273334407257874988143075901832296225696401 + (2025517023872443361860410308658945923644405 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P00LogArgument.num = (7273334407257874988143075901832296225696401 : Int) ∧ q11EdgeS001G008082P00LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (-436339541607058429840697050609489121736399) (2025517023872443361860410308658945923644405) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7273334407257874988143075901832296225696401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7273334407257874988143075901832296225696401 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7273334407257874988143075901832296225696401 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7273334407257874988143075901832296225696401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (7273334407257874988143075901832296225696401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P00LogArgument / pow2z (2 : Int)) = N3.frac (7273334407257874988143075901832296225696401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6267325060838603812515091825209240100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6267325060838603812515091825209240099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7273334407257874988143075901832296225696401 : Int) * 3 ≤ (4 : Int) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3249297021580790285631139595340071722910797 rfl
  have hBridge42 : (q11EdgeS001G008082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6267325060838603812515091825209240100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6267325060838603812515091825209240099999999 rfl
  have hInt45 : (2 : Int) * 6267325060838603812515091825209240100000000 ≤ (7273334407257874988143075901832296225696401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9285353100096417339399044055078408477089203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7273334407257874988143075901832296225696401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G008082P00LogDown_exact : rdn (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK) = q11EdgeS001G008082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogArgument = N3.frac (7273334407257874988143075901832296225696401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7273334407257874988143075901832296225696401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (7273334407257874988143075901832296225696401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK) = N3.frac (7273334407257874988143075901832296225696401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6267325060838603812515091825209240100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276001432166 : Int) * 6267325060838603812515091825209240100000000 ≤ (7273334407257874988143075901832296225696401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3372691058785160951157893866713886094834176 rfl
  have hInt18 : (7273334407257874988143075901832296225696401 : Int) * 1099511627776 < ((1276001432166 : Int)+1) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2894634002053442861357197958495354005165823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK)) = N3.frac (1276001432166) 1099511627776 := root129_rdn_cert (1276001432166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P00LogDown = N3.frac (638000716083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276001432166 : Int) * 549755813888 = (638000716083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK)) = q11EdgeS001G008082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P00LogUp_exact : rup (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK) = q11EdgeS001G008082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogArgument = N3.frac (7273334407257874988143075901832296225696401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7273334407257874988143075901832296225696401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (7273334407257874988143075901832296225696401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK) = N3.frac (7273334407257874988143075901832296225696401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6267325060838603812515091825209240100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276001432167 : Int)-1) * 6267325060838603812515091825209240100000000 < (7273334407257874988143075901832296225696401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3372691058785160951157893866713886094834175 rfl
  have hInt18 : (7273334407257874988143075901832296225696401 : Int) * 1099511627776 ≤ (1276001432167 : Int) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2894634002053442861357197958495354005165824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK)) = N3.frac (1276001432167) 1099511627776 := root129_rup_cert (1276001432167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P00LogUp = N3.frac (1276001432167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276001432167 : Int) * 1099511627776 = (1276001432167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P00LogArgument / pow2z q11EdgeS001G008082P00LogK)) = q11EdgeS001G008082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P00LogY_exact : logCoordinate q11EdgeS001G008082P00LogDown = q11EdgeS001G008082P00LogY := by
  have hBridge1 : q11EdgeS001G008082P00LogDown = N3.frac (638000716083) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638000716083 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88244902195 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P00LogDown - (1 : Rat)) = N3.frac (88244902195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638000716083 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1187756529971 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P00LogDown + (1 : Rat)) = N3.frac (1187756529971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88244902195 : Int) * 549755813888 * (1187756529971 : Int) = (88244902195 : Int) * 549755813888 * (1187756529971 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P00LogDown - (1 : Rat)) / (q11EdgeS001G008082P00LogDown + (1 : Rat))) = N3.frac (88244902195) (1187756529971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P00LogDown = ((q11EdgeS001G008082P00LogDown - (1 : Rat)) / (q11EdgeS001G008082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P00LogDown = N3.frac (88244902195) (1187756529971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt23 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88244902195 : Int) * 1187756529971 = (88244902195 : Int) * 1187756529971 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P00LogDown = q11EdgeS001G008082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P00LogH0 : Rat := ((3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068 : Rat) / 3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293)
def q11EdgeS001G008082P00LogH1 : Rat := ((918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431 : Rat) / 2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973)
def q11EdgeS001G008082P00LogH2 : Rat := ((1953503019722667026172123830619733772552080374071283914708948186251373151328 : Rat) / 9728990948730244028914367507042998580355744088953677572186131528562316507265)
def q11EdgeS001G008082P00LogH3 : Rat := ((197885422732556484378255609765067927258603594785119 : Rat) / 1379249837770664964495803417746575254485314498905733)
def q11EdgeS001G008082P00LogH4 : Rat := ((15588505784246907276231476 : Rat) / 139665791874386351104823259)
def q11EdgeS001G008082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P00LogP1 : Rat := ((7787162763405115818025 : Rat) / 1410765574488751021260841)
def q11EdgeS001G008082P00LogP2 : Rat := ((60639903903763199794817247232164064914900625 : Rat) / 1990259506162575706343150674958983051205360027281)
def q11EdgeS001G008082P00LogP3 : Rat := ((472212801655849309286860527597241723479865723094436043708458765625 : Rat) / 2807789595593144019888706351238960629251296995369026716359633918777003321)
def q11EdgeS001G008082P00LogP4 : Rat := ((3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625 : Rat) / 3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961)
def q11EdgeS001G008082P00LogP5 : Rat := ((28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625 : Rat) / 5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201)
def q11EdgeS001G008082P00LogP6 : Rat := ((222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625 : Rat) / 7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041)
theorem q11EdgeS001G008082P00LogH6_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 6 0 = q11EdgeS001G008082P00LogH6 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P00LogH5_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 5 1 = q11EdgeS001G008082P00LogH5 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787162763405115818025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1410765574488751021260841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH6)) = q11EdgeS001G008082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 5 0 q11EdgeS001G008082P00LogH6 q11EdgeS001G008082P00LogH5 q11EdgeS001G008082P00LogH6_exact hBridge32
theorem q11EdgeS001G008082P00LogH4_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 4 2 = q11EdgeS001G008082P00LogH4 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH4 = N3.frac (15588505784246907276231476) (139665791874386351104823259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15518421319376261233869251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787162763405115818025 : Int) * (1 : Int) * (15518421319376261233869251 : Int) = (7787162763405115818025 : Int) * 1410765574488751021260841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH5) = N3.frac (7787162763405115818025) (15518421319376261233869251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15518421319376261233869251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139665791874386351104823259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15518421319376261233869251 + (7787162763405115818025 : Int) * 9) * (139665791874386351104823259 : Int) = (15588505784246907276231476 : Int) * 9 * 15518421319376261233869251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH5)) = N3.frac (15588505784246907276231476) (139665791874386351104823259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139665791874386351104823259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139665791874386351104823259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15588505784246907276231476 : Int) * 139665791874386351104823259 = (15588505784246907276231476 : Int) * 139665791874386351104823259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH5)) = q11EdgeS001G008082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 4 1 q11EdgeS001G008082P00LogH5 q11EdgeS001G008082P00LogH4 q11EdgeS001G008082P00LogH5_exact hBridge32
theorem q11EdgeS001G008082P00LogH3_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 3 3 = q11EdgeS001G008082P00LogH3 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH3 = N3.frac (197885422732556484378255609765067927258603594785119) (1379249837770664964495803417746575254485314498905733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P00LogH4 = N3.frac (15588505784246907276231476) (139665791874386351104823259) := rfl
  have hInt19 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139665791874386351104823259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197035691110094994927971916820939322069330642700819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787162763405115818025 : Int) * (15588505784246907276231476 : Int) * (197035691110094994927971916820939322069330642700819 : Int) = (121390231780212778611956134875515027038993154900 : Int) * 1410765574488751021260841 * 139665791874386351104823259 := rfl
  have hBridge23 : ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH4) = N3.frac (121390231780212778611956134875515027038993154900) (197035691110094994927971916820939322069330642700819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197035691110094994927971916820939322069330642700819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1379249837770664964495803417746575254485314498905733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197035691110094994927971916820939322069330642700819 + (121390231780212778611956134875515027038993154900 : Int) * 7) * (1379249837770664964495803417746575254485314498905733 : Int) = (197885422732556484378255609765067927258603594785119 : Int) * 7 * 197035691110094994927971916820939322069330642700819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH4)) = N3.frac (197885422732556484378255609765067927258603594785119) (1379249837770664964495803417746575254485314498905733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1379249837770664964495803417746575254485314498905733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1379249837770664964495803417746575254485314498905733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197885422732556484378255609765067927258603594785119 : Int) * 1379249837770664964495803417746575254485314498905733 = (197885422732556484378255609765067927258603594785119 : Int) * 1379249837770664964495803417746575254485314498905733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH4)) = q11EdgeS001G008082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 3 2 q11EdgeS001G008082P00LogH4 q11EdgeS001G008082P00LogH3 q11EdgeS001G008082P00LogH4_exact hBridge32
theorem q11EdgeS001G008082P00LogH2_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 2 4 = q11EdgeS001G008082P00LogH2 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH2 = N3.frac (1953503019722667026172123830619733772552080374071283914708948186251373151328) (9728990948730244028914367507042998580355744088953677572186131528562316507265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P00LogH3 = N3.frac (197885422732556484378255609765067927258603594785119) (1379249837770664964495803417746575254485314498905733) := rfl
  have hInt19 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1379249837770664964495803417746575254485314498905733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1945798189746048805782873501408599716071148817790735514437226305712463301453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787162763405115818025 : Int) * (197885422732556484378255609765067927258603594785119 : Int) * (1945798189746048805782873501408599716071148817790735514437226305712463301453 : Int) = (1540965995323644077850065842226811296186311256109680054344376107781969975 : Int) * 1410765574488751021260841 * 1379249837770664964495803417746575254485314498905733 := rfl
  have hBridge23 : ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH3) = N3.frac (1540965995323644077850065842226811296186311256109680054344376107781969975) (1945798189746048805782873501408599716071148817790735514437226305712463301453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1945798189746048805782873501408599716071148817790735514437226305712463301453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9728990948730244028914367507042998580355744088953677572186131528562316507265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1945798189746048805782873501408599716071148817790735514437226305712463301453 + (1540965995323644077850065842226811296186311256109680054344376107781969975 : Int) * 5) * (9728990948730244028914367507042998580355744088953677572186131528562316507265 : Int) = (1953503019722667026172123830619733772552080374071283914708948186251373151328 : Int) * 5 * 1945798189746048805782873501408599716071148817790735514437226305712463301453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH3)) = N3.frac (1953503019722667026172123830619733772552080374071283914708948186251373151328) (9728990948730244028914367507042998580355744088953677572186131528562316507265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9728990948730244028914367507042998580355744088953677572186131528562316507265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9728990948730244028914367507042998580355744088953677572186131528562316507265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1953503019722667026172123830619733772552080374071283914708948186251373151328 : Int) * 9728990948730244028914367507042998580355744088953677572186131528562316507265 = (1953503019722667026172123830619733772552080374071283914708948186251373151328 : Int) * 9728990948730244028914367507042998580355744088953677572186131528562316507265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH3)) = q11EdgeS001G008082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 2 3 q11EdgeS001G008082P00LogH3 q11EdgeS001G008082P00LogH2 q11EdgeS001G008082P00LogH3_exact hBridge32
theorem q11EdgeS001G008082P00LogH1_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 1 5 = q11EdgeS001G008082P00LogH1 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH1 = N3.frac (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431) (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P00LogH2 = N3.frac (1953503019722667026172123830619733772552080374071283914708948186251373151328) (9728990948730244028914367507042998580355744088953677572186131528562316507265) := rfl
  have hInt19 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9728990948730244028914367507042998580355744088953677572186131528562316507265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787162763405115818025 : Int) * (1953503019722667026172123830619733772552080374071283914708948186251373151328 : Int) * (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) = (3042449194676760445420953016673864815336836351425233628175965096328484287179986138348752967017440 : Int) * 1410765574488751021260841 * 9728990948730244028914367507042998580355744088953677572186131528562316507265 := rfl
  have hBridge23 : ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH2) = N3.frac (3042449194676760445420953016673864815336836351425233628175965096328484287179986138348752967017440) (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 + (3042449194676760445420953016673864815336836351425233628175965096328484287179986138348752967017440 : Int) * 3) * (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) = (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431 : Int) * 3 * 2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH2)) = N3.frac (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431) (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431 : Int) * 2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 = (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431 : Int) * 2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH2)) = q11EdgeS001G008082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 1 4 q11EdgeS001G008082P00LogH2 q11EdgeS001G008082P00LogH1 q11EdgeS001G008082P00LogH2_exact hBridge32
theorem q11EdgeS001G008082P00LogH0_exact : hsum (q11EdgeS001G008082P00LogY ^ 2) 0 6 = q11EdgeS001G008082P00LogH0 := by
  have hBridge1 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt2 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge6 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge8 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P00LogH0 = N3.frac (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068) (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P00LogH1 = N3.frac (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431) (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973) := rfl
  have hInt19 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7787162763405115818025 : Int) * (918064149526762197154809981262624608700623450738416250889875409079612020312053885085191810809451431 : Int) * (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) = (7149114959611988962574961016559055249643583841187008484097095189066352337600844189943227377272067899190365806871071843775 : Int) * 1410765574488751021260841 * 2745065100996256310128167084737852231655859843160973051785098331949850608074621696840529173527301973 := rfl
  have hBridge23 : ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH1) = N3.frac (7149114959611988962574961016559055249643583841187008484097095189066352337600844189943227377272067899190365806871071843775) (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 + (7149114959611988962574961016559055249643583841187008484097095189066352337600844189943227377272067899190365806871071843775 : Int) * 1) * (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) = (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068 : Int) * 1 * 3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH1)) = N3.frac (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068) (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068 : Int) * 3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 = (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068 : Int) * 3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P00LogY ^ 2) * q11EdgeS001G008082P00LogH1)) = q11EdgeS001G008082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 0 5 q11EdgeS001G008082P00LogH1 q11EdgeS001G008082P00LogH0 q11EdgeS001G008082P00LogH1_exact hBridge32
theorem q11EdgeS001G008082P00LogP0_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P00LogP0 := by
  have hBridge1 : q11EdgeS001G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P00LogP1_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P00LogP1 := by
  have hBridge1 : q11EdgeS001G008082P00LogP1 = N3.frac (7787162763405115818025) (1410765574488751021260841) := rfl
  have hBridge2 : q11EdgeS001G008082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt4 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge8 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge10 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7787162763405115818025 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1 * 1410765574488751021260841 := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogP0 * (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7787162763405115818025 : Int) * 1410765574488751021260841 = (7787162763405115818025 : Int) * 1410765574488751021260841 := rfl
  have hBridge19 : (q11EdgeS001G008082P00LogP0 * (q11EdgeS001G008082P00LogY ^ 2)) = q11EdgeS001G008082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 0 q11EdgeS001G008082P00LogP0 q11EdgeS001G008082P00LogP1 q11EdgeS001G008082P00LogP0_exact hBridge19
theorem q11EdgeS001G008082P00LogP2_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P00LogP2 := by
  have hBridge1 : q11EdgeS001G008082P00LogP2 = N3.frac (60639903903763199794817247232164064914900625) (1990259506162575706343150674958983051205360027281) := rfl
  have hBridge2 : q11EdgeS001G008082P00LogP1 = N3.frac (7787162763405115818025) (1410765574488751021260841) := rfl
  have hBridge3 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt4 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge8 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge10 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge9.trans hBridge8
  have hInt11 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1990259506162575706343150674958983051205360027281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7787162763405115818025 : Int) * (7787162763405115818025 : Int) * (1990259506162575706343150674958983051205360027281 : Int) = (60639903903763199794817247232164064914900625 : Int) * 1410765574488751021260841 * 1410765574488751021260841 := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogP1 * (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (60639903903763199794817247232164064914900625) (1990259506162575706343150674958983051205360027281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1990259506162575706343150674958983051205360027281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1990259506162575706343150674958983051205360027281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60639903903763199794817247232164064914900625 : Int) * 1990259506162575706343150674958983051205360027281 = (60639903903763199794817247232164064914900625 : Int) * 1990259506162575706343150674958983051205360027281 := rfl
  have hBridge19 : (q11EdgeS001G008082P00LogP1 * (q11EdgeS001G008082P00LogY ^ 2)) = q11EdgeS001G008082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 1 q11EdgeS001G008082P00LogP1 q11EdgeS001G008082P00LogP2 q11EdgeS001G008082P00LogP1_exact hBridge19
theorem q11EdgeS001G008082P00LogP3_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P00LogP3 := by
  have hBridge1 : q11EdgeS001G008082P00LogP3 = N3.frac (472212801655849309286860527597241723479865723094436043708458765625) (2807789595593144019888706351238960629251296995369026716359633918777003321) := rfl
  have hBridge2 : q11EdgeS001G008082P00LogP2 = N3.frac (60639903903763199794817247232164064914900625) (1990259506162575706343150674958983051205360027281) := rfl
  have hBridge3 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt4 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge8 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge10 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge9.trans hBridge8
  have hInt11 : (1990259506162575706343150674958983051205360027281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2807789595593144019888706351238960629251296995369026716359633918777003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60639903903763199794817247232164064914900625 : Int) * (7787162763405115818025 : Int) * (2807789595593144019888706351238960629251296995369026716359633918777003321 : Int) = (472212801655849309286860527597241723479865723094436043708458765625 : Int) * 1990259506162575706343150674958983051205360027281 * 1410765574488751021260841 := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogP2 * (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (472212801655849309286860527597241723479865723094436043708458765625) (2807789595593144019888706351238960629251296995369026716359633918777003321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2807789595593144019888706351238960629251296995369026716359633918777003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2807789595593144019888706351238960629251296995369026716359633918777003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472212801655849309286860527597241723479865723094436043708458765625 : Int) * 2807789595593144019888706351238960629251296995369026716359633918777003321 = (472212801655849309286860527597241723479865723094436043708458765625 : Int) * 2807789595593144019888706351238960629251296995369026716359633918777003321 := rfl
  have hBridge19 : (q11EdgeS001G008082P00LogP2 * (q11EdgeS001G008082P00LogY ^ 2)) = q11EdgeS001G008082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 2 q11EdgeS001G008082P00LogP2 q11EdgeS001G008082P00LogP3 q11EdgeS001G008082P00LogP2_exact hBridge19
theorem q11EdgeS001G008082P00LogP4_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P00LogP4 := by
  have hBridge1 : q11EdgeS001G008082P00LogP4 = N3.frac (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625) (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961) := rfl
  have hBridge2 : q11EdgeS001G008082P00LogP3 = N3.frac (472212801655849309286860527597241723479865723094436043708458765625) (2807789595593144019888706351238960629251296995369026716359633918777003321) := rfl
  have hBridge3 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt4 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge8 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge10 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge9.trans hBridge8
  have hInt11 : (2807789595593144019888706351238960629251296995369026716359633918777003321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472212801655849309286860527597241723479865723094436043708458765625 : Int) * (7787162763405115818025 : Int) * (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 : Int) = (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625 : Int) * 2807789595593144019888706351238960629251296995369026716359633918777003321 * 1410765574488751021260841 := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogP3 * (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625) (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625 : Int) * 3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 = (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625 : Int) * 3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 := rfl
  have hBridge19 : (q11EdgeS001G008082P00LogP3 * (q11EdgeS001G008082P00LogY ^ 2)) = q11EdgeS001G008082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 3 q11EdgeS001G008082P00LogP3 q11EdgeS001G008082P00LogP4 q11EdgeS001G008082P00LogP3_exact hBridge19
theorem q11EdgeS001G008082P00LogP5_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P00LogP5 := by
  have hBridge1 : q11EdgeS001G008082P00LogP5 = N3.frac (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625) (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201) := rfl
  have hBridge2 : q11EdgeS001G008082P00LogP4 = N3.frac (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625) (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961) := rfl
  have hBridge3 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt4 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge8 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge10 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge9.trans hBridge8
  have hInt11 : (3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3677197945457635357842596853137652342613992807662268144080111119968941349323153625390625 : Int) * (7787162763405115818025 : Int) * (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 : Int) = (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625 : Int) * 3961132901870499726014671117947838718118123871805155918881815774819409246860925969466853064252961 * 1410765574488751021260841 := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogP4 * (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625) (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625 : Int) * 5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 = (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625 : Int) * 5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 := rfl
  have hBridge19 : (q11EdgeS001G008082P00LogP4 * (q11EdgeS001G008082P00LogY ^ 2)) = q11EdgeS001G008082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 4 q11EdgeS001G008082P00LogP4 q11EdgeS001G008082P00LogP5 q11EdgeS001G008082P00LogP4_exact hBridge19
theorem q11EdgeS001G008082P00LogP6_exact : (q11EdgeS001G008082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P00LogP6 := by
  have hBridge1 : q11EdgeS001G008082P00LogP6 = N3.frac (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625) (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041) := rfl
  have hBridge2 : q11EdgeS001G008082P00LogP5 = N3.frac (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625) (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201) := rfl
  have hBridge3 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hInt4 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge8 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge10 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge9.trans hBridge8
  have hInt11 : (5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28634938914537494106337969510949073258992553691283560834789326449440278569479353752694622990319742457041015625 : Int) * (7787162763405115818025 : Int) * (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 : Int) = (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625 : Int) * 5588229933933628970777055650259598180134949651110499646082694886988567945802605992026199577107277457976930711155987600201 * 1410765574488751021260841 := rfl
  have hBridge15 : (q11EdgeS001G008082P00LogP5 * (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625) (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625 : Int) * 7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 = (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625 : Int) * 7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 := rfl
  have hBridge19 : (q11EdgeS001G008082P00LogP5 * (q11EdgeS001G008082P00LogY ^ 2)) = q11EdgeS001G008082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00LogY ^ 2) 5 q11EdgeS001G008082P00LogP5 q11EdgeS001G008082P00LogP6 q11EdgeS001G008082P00LogP5_exact hBridge19
def q11EdgeS001G008082P00LogPositive : QI := ⟨((843962894433 : Rat) / 549755813888), ((421981447217 : Rat) / 274877906944)⟩
theorem q11EdgeS001G008082P00LogPositive_exact : logPos q11EdgeS001G008082P00LogArgument q11EdgeS001G008082P00LogK = q11EdgeS001G008082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P00LogArgument q11EdgeS001G008082P00LogK q11EdgeS001G008082P00LogDown q11EdgeS001G008082P00LogUp q11EdgeS001G008082P00LogY q11EdgeS001G008082P00LogH0 q11EdgeS001G008082P00LogP6 q11EdgeS001G008082P00LogPositive
    q11EdgeS001G008082P00LogDown_exact q11EdgeS001G008082P00LogUp_exact q11EdgeS001G008082P00LogY_exact q11EdgeS001G008082P00LogH0_exact q11EdgeS001G008082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00LogDown = N3.frac (638000716083) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082P00LogUp = N3.frac (1276001432167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082P00LogY = N3.frac (88244902195) (1187756529971) := rfl
  have hBridge7 : q11EdgeS001G008082P00LogH0 = N3.frac (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068) (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293) := rfl
  have hBridge8 : q11EdgeS001G008082P00LogP6 = N3.frac (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625) (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638000716083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638000716082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1187756529971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187756529970 rfl
  have hInt15 : (0 : Int) * 1187756529971 ≤ (88244902195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88244902195 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G008082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88244902195 : Int) * (3879792459175616865711074526646460594083163692060763263219404651872143938778806796664099534312615346277203348637970478783068 : Int) * (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) = (342371906096850840643466220732272836467790375702077152159845404330585365522497873510424715673161787786887866858684191363509158282034260 : Int) * 1187756529971 * 3872643344216004876748499565629901538833520108219576254735307556683077586441205952474156306935343278378012982831099406939293 := rfl
  have hBridge21 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0) = N3.frac (342371906096850840643466220732272836467790375702077152159845404330585365522497873510424715673161787786887866858684191363509158282034260) (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (342371906096850840643466220732272836467790375702077152159845404330585365522497873510424715673161787786887866858684191363509158282034260 : Int) * (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) = (684743812193701681286932441464545672935580751404154304319690808661170731044995747020849431346323575573775733717368382727018316564068520 : Int) * 1 * 4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) = N3.frac (684743812193701681286932441464545672935580751404154304319690808661170731044995747020849431346323575573775733717368382727018316564068520) (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9363895266402130766318658730139643168570118287591577672923377626959184944632621213936643927840187296508797684708139313211270760666135084051005933498881887811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88244902195 : Int) * (222984930047666480174665760958114666927331512006473963682744710936752869331700299096346384254412843665962278160492666340898681640625 : Int) * (9363895266402130766318658730139643168570118287591577672923377626959184944632621213936643927840187296508797684708139313211270760666135084051005933498881887811 : Int) = (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * 1187756529971 * 7883682413121111240111785330368072102412093140470066179301080791497661804129212748892562264050925994207141541490953889274351893864217516845029041 := rfl
  have hBridge31 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) = N3.frac (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875) (9363895266402130766318658730139643168570118287591577672923377626959184944632621213936643927840187296508797684708139313211270760666135084051005933498881887811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1187756529971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88244902195 : Int) * (88244902195 : Int) * (1410765574488751021260841 : Int) = (7787162763405115818025 : Int) * 1187756529971 * 1187756529971 := rfl
  have hBridge36 : (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) = N3.frac (7787162763405115818025) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G008082P00LogY ^ 2) = (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogY) := pow_two q11EdgeS001G008082P00LogY
  have hBridge38 : (q11EdgeS001G008082P00LogY ^ 2) = N3.frac (7787162763405115818025) (1410765574488751021260841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1410765574488751021260841 - (7787162763405115818025 : Int) * 1) * (1410765574488751021260841 : Int) = (1402978411725345905442816 : Int) * 1 * 1410765574488751021260841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2)) = N3.frac (1402978411725345905442816) (1410765574488751021260841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9363895266402130766318658730139643168570118287591577672923377626959184944632621213936643927840187296508797684708139313211270760666135084051005933498881887811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1410765574488751021260841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9312208311561758365925801356190354355894773782303063641340474027418997354961392856231213122025715615952499230183032729822490388025183551691903651581091905536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1402978411725345905442816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * 1410765574488751021260841 * (9312208311561758365925801356190354355894773782303063641340474027418997354961392856231213122025715615952499230183032729822490388025183551691903651581091905536 : Int) = (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * 9363895266402130766318658730139643168570118287591577672923377626959184944632621213936643927840187296508797684708139313211270760666135084051005933498881887811 * (1402978411725345905442816 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))) = N3.frac (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875) (9312208311561758365925801356190354355894773782303063641340474027418997354961392856231213122025715615952499230183032729822490388025183551691903651581091905536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9312208311561758365925801356190354355894773782303063641340474027418997354961392856231213122025715615952499230183032729822490388025183551691903651581091905536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * (4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 : Int) = (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * 1 * 9312208311561758365925801356190354355894773782303063641340474027418997354961392856231213122025715615952499230183032729822490388025183551691903651581091905536 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2)))) = N3.frac (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875) (4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G008082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G008082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G008082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G008082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276001432167 : Int) * 549755813888 - (638000716083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G008082P00LogUp - q11EdgeS001G008082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276001432166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638000716083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276001432166 : Int) = (1 : Int) * 1099511627776 * (638000716083 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G008082P00LogUp - q11EdgeS001G008082P00LogDown) / q11EdgeS001G008082P00LogDown) = N3.frac (1) (1276001432166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((684743812193701681286932441464545672935580751404154304319690808661170731044995747020849431346323575573775733717368382727018316564068520 : Int) * 4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 - (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * 4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503) * (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) = (160113464345041809459543598318974404080930696117259152708712649076207822009295619428578706348828287395906419991025477468963652399216580641926966162534952755595 : Int) * 4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 * 4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) = N3.frac (160113464345041809459543598318974404080930696117259152708712649076207822009295619428578706348828287395906419991025477468963652399216580641926966162534952755595) (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G008082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((160113464345041809459543598318974404080930696117259152708712649076207822009295619428578706348828287395906419991025477468963652399216580641926966162534952755595 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408) * (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 : Int) = (787332682871126981968380491983485184839389093505481791367544551648859814951026582527535894082238792367617274961153938930083013815997944837631789439659339467051347026332898311 : Int) * 1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogK : Rat) * L2.lo)) = N3.frac (787332682871126981968380491983485184839389093505481791367544551648859814951026582527535894082238792367617274961153938930083013815997944837631789439659339467051347026332898311) (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((684743812193701681286932441464545672935580751404154304319690808661170731044995747020849431346323575573775733717368382727018316564068520 : Int) * 4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 + (19677283343015245230993286592564078274597370449352763131997789025767303785061507906809333560372549386454666486832059854267372689781395263671875 : Int) * 4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503) * (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) = (160113464345050900364448071362271122979336460721422016693860250052774804987825523922927404765481233308011312108842019524880568810869252168109645167146769161845 : Int) * 4599757420341290865887611385353372628603294946797936287256437260621346624648372581119253837181387733783967773709453831169170691532050503 * 4656104155780879182962900678095177177947386891151531820670237013709498677480696428115606561012857807976249615091516364911245194012591775845951825790545952768 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) = N3.frac (160113464345050900364448071362271122979336460721422016693860250052774804987825523922927404765481233308011312108842019524880568810869252168109645167146769161845) (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276001432166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((160113464345050900364448071362271122979336460721422016693860250052774804987825523922927404765481233308011312108842019524880568810869252168109645167146769161845 : Int) * 1276001432166 + (1 : Int) * 1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408) * (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) = (160113464345893814825883769257840650996900193578729865481245389093801282197418889785000780668863859539760285725332587884014436877467374560155377905118197423733 : Int) * 1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 * 1276001432166 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogUp - q11EdgeS001G008082P00LogDown) / q11EdgeS001G008082P00LogDown)) = N3.frac (160113464345893814825883769257840650996900193578729865481245389093801282197418889785000780668863859539760285725332587884014436877467374560155377905118197423733) (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G008082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((160113464345893814825883769257840650996900193578729865481245389093801282197418889785000780668863859539760285725332587884014436877467374560155377905118197423733 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408) * (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 : Int) = (787332682871533249787065685550206630446812092684726159266840564890296519533847913483401688602155161755073823635496595410078651614509008641694350008572352004329918032876645369 : Int) * 1075560059985383091264430056639985928105846371856003850574824750166894194498040874894705115593970153642513661086140280294497639816908700220414871757616115089408 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogUp - q11EdgeS001G008082P00LogDown) / q11EdgeS001G008082P00LogDown)) + ((q11EdgeS001G008082P00LogK : Rat) * L2.hi)) = N3.frac (787332682871533249787065685550206630446812092684726159266840564890296519533847913483401688602155161755073823635496595410078651614509008641694350008572352004329918032876645369) (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687925788866 : Int) * 512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 ≤ (787332682871126981968380491983485184839389093505481791367544551648859814951026582527535894082238792367617274961153938930083013815997944837631789439659339467051347026332898311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124167019282470323003060451237439446731926164001673503769234894995695208070660265951297158174885397694601998060324383008296369356929284361670328124790023896742157987491086336 rfl
  have hInt114 : (787332682871126981968380491983485184839389093505481791367544551648859814951026582527535894082238792367617274961153938930083013815997944837631789439659339467051347026332898311 : Int) * 1099511627776 < ((1687925788866 : Int)+1) * 512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388699983197742408961255943873637827641055084785254601859171987369957922698135164658742131105991788910142751526801528844777532685892933684715852637317880103257842012508913663 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogK : Rat) * L2.lo))) = N3.frac (1687925788866) 1099511627776 := root129_rdn_cert (1687925788866 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687925788868 : Int)-1) * 512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 < (787332682871533249787065685550206630446812092684726159266840564890296519533847913483401688602155161755073823635496595410078651614509008641694350008572352004329918032876645369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57996207437819597694283979511869068509831857849906561700149161361162683160682583334045625484454080487326401585196568375435339664327759179423185173739608464856233483482169343 rfl
  have hInt118 : (787332682871533249787065685550206630446812092684726159266840564890296519533847913483401688602155161755073823635496595410078651614509008641694350008572352004329918032876645369 : Int) * 1099511627776 ≤ (1687925788868 : Int) * 512867002480212731964316395111077274372981248786928105628406882365653130768795430610039289280877186604744749587125911853073902042822218046386180762107904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454870795042393134270032415599208205863149390937021543928257721004490447608112847275993663796423106117418348001929343477638562378494458866962995588368295535143766516517830656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogUp - q11EdgeS001G008082P00LogDown) / q11EdgeS001G008082P00LogDown)) + ((q11EdgeS001G008082P00LogK : Rat) * L2.hi))) = N3.frac (1687925788868) 1099511627776 := root129_rup_cert (1687925788868 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G008082P00LogPositive.lo = N3.frac (843962894433) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G008082P00LogPositive.hi = N3.frac (421981447217) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687925788866 : Int) * 549755813888 = (843962894433 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogK : Rat) * L2.lo))) = q11EdgeS001G008082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687925788868 : Int) * 274877906944 = (421981447217 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P00LogY * q11EdgeS001G008082P00LogP6) / ((1 : Rat) - (q11EdgeS001G008082P00LogY ^ 2))))) + ((q11EdgeS001G008082P00LogUp - q11EdgeS001G008082P00LogDown) / q11EdgeS001G008082P00LogDown)) + ((q11EdgeS001G008082P00LogK : Rat) * L2.hi))) = q11EdgeS001G008082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G008082P00LogValue : QI := ⟨((843962894433 : Rat) / 549755813888), ((421981447217 : Rat) / 274877906944)⟩
theorem q11EdgeS001G008082P00LogValue_exact : logI q11EdgeS001G008082P00LogArgument = q11EdgeS001G008082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P00LogArgument q11EdgeS001G008082P00LogK q11EdgeS001G008082P00LogPositive q11EdgeS001G008082P00LogValue q11EdgeS001G008082P00LogK_exact q11EdgeS001G008082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00LogArgument = N3.frac (7273334407257874988143075901832296225696401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (7273334407257874988143075901832296225696401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7273334407257874988143075901832296225696400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P00LogPositive.lo = N3.frac (843962894433) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G008082P00LogPositive.hi = N3.frac (421981447217) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G008082P00LogValue.lo = N3.frac (843962894433) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G008082P00LogValue.hi = N3.frac (421981447217) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (843962894433 : Int) * 549755813888 = (843962894433 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G008082P00LogPositive.lo = q11EdgeS001G008082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421981447217 : Int) * 274877906944 = (421981447217 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G008082P00LogPositive.hi = q11EdgeS001G008082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P00AtanMagnitude : Rat := ((2694807130892924771799 : Rat) / 106531378225000000000)
def q11EdgeS001G008082P00AtanReduced : Rat := ((106531378225000000000 : Rat) / 2694807130892924771799)
def q11EdgeS001G008082P00AtanRatio : Rat := ((106531378225000000000 : Rat) / 2694807130892924771799)
def q11EdgeS001G008082P00AtanDown : Rat := ((1358312527 : Rat) / 34359738368)
def q11EdgeS001G008082P00AtanUp : Rat := ((43466000865 : Rat) / 1099511627776)
def q11EdgeS001G008082P00AtanIndex : Nat := 0
theorem q11EdgeS001G008082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P00AtanArgument = q11EdgeS001G008082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P00AtanArgument = N3.frac (2694807130892924771799) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (2694807130892924771799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694807130892924771799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P00AtanMagnitude = N3.frac (2694807130892924771799) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694807130892924771799 : Int) * 106531378225000000000 = (2694807130892924771799 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082P00AtanArgument = q11EdgeS001G008082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P00AtanMagnitude = q11EdgeS001G008082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P00AtanMagnitude = N3.frac (2694807130892924771799) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (2694807130892924771799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2588275752667924771798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (2694807130892924771799 : Int) = (106531378225000000000 : Int) * 1 * (2694807130892924771799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P00AtanMagnitude) = N3.frac (106531378225000000000) (2694807130892924771799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P00AtanReduced = N3.frac (106531378225000000000) (2694807130892924771799) := rfl
  have hInt14 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 2694807130892924771799 = (106531378225000000000 : Int) * 2694807130892924771799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P00AtanMagnitude) = q11EdgeS001G008082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P00AtanIndex_exact : atIdx q11EdgeS001G008082P00AtanReduced = q11EdgeS001G008082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P00AtanReduced = N3.frac (106531378225000000000) (2694807130892924771799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2694807130892924771799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694807130892924771798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 2694807130892924771799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842556105092924771798 rfl
  have hBridge13 : q11EdgeS001G008082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P00AtanIndex]
theorem q11EdgeS001G008082P00AtanRatio_exact : (q11EdgeS001G008082P00AtanReduced - (q11EdgeS001G008082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P00AtanReduced * ((q11EdgeS001G008082P00AtanIndex : Rat) / 4)) = q11EdgeS001G008082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P00AtanReduced = N3.frac (106531378225000000000) (2694807130892924771799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 2694807130892924771799) * (2694807130892924771799 : Int) = (106531378225000000000 : Int) * 2694807130892924771799 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P00AtanReduced - ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (2694807130892924771799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2694807130892924771799 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P00AtanReduced * ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P00AtanReduced * ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (2694807130892924771799 : Int) = (106531378225000000000 : Int) * 2694807130892924771799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P00AtanReduced - ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P00AtanReduced * ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (2694807130892924771799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P00AtanRatio = N3.frac (106531378225000000000) (2694807130892924771799) := rfl
  have hInt35 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2694807130892924771799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 2694807130892924771799 = (106531378225000000000 : Int) * 2694807130892924771799 := rfl
  have hBridge38 : ((q11EdgeS001G008082P00AtanReduced - ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P00AtanReduced * ((q11EdgeS001G008082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P00AtanDown_exact : rdn q11EdgeS001G008082P00AtanRatio = q11EdgeS001G008082P00AtanDown := by
  have hBridge1 : q11EdgeS001G008082P00AtanRatio = N3.frac (106531378225000000000) (2694807130892924771799) := rfl
  have hInt2 : 0 < (2694807130892924771799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43466000864 : Int) * 2694807130892924771799 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685242355097663165664 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((43466000864 : Int)+1) * 2694807130892924771799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009564775795261606134 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P00AtanRatio) = N3.frac (43466000864) 1099511627776 := root129_rdn_cert (43466000864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43466000864 : Int) * 34359738368 = (1358312527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P00AtanRatio) = q11EdgeS001G008082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P00AtanUp_exact : rup q11EdgeS001G008082P00AtanRatio = q11EdgeS001G008082P00AtanUp := by
  have hBridge1 : q11EdgeS001G008082P00AtanRatio = N3.frac (106531378225000000000) (2694807130892924771799) := rfl
  have hInt2 : 0 < (2694807130892924771799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43466000865 : Int)-1) * 2694807130892924771799 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1685242355097663165663 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (43466000865 : Int) * 2694807130892924771799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1009564775795261606135 rfl
  have hBridge5 : (rup q11EdgeS001G008082P00AtanRatio) = N3.frac (43466000865) 1099511627776 := root129_rup_cert (43466000865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P00AtanUp = N3.frac (43466000865) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43466000865 : Int) * 1099511627776 = (43466000865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P00AtanRatio) = q11EdgeS001G008082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P00AtanH0 : Rat := ((722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007 : Rat) / (315 * 2 ^ 350))
def q11EdgeS001G008082P00AtanH1 : Rat := ((203789180369134778453415984861122507593342472048002673610482602770423691421727767479057 : Rat) / (315 * 2 ^ 280))
def q11EdgeS001G008082P00AtanH2 : Rat := ((103551206819024340970313499788633827169434743592060058737584779087 : Rat) / (315 * 2 ^ 210))
def q11EdgeS001G008082P00AtanH3 : Rat := ((12528941222663511705860536180309145962489565 : Rat) / (63 * 2 ^ 140))
def q11EdgeS001G008082P00AtanH4 : Rat := ((1179082064691134382373 : Rat) / (9 * 2 ^ 70))
def q11EdgeS001G008082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P00AtanP1 : Rat := ((1845012921005125729 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G008082P00AtanP2 : Rat := ((3404072678675866313469115091097781441 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G008082P00AtanP3 : Rat := ((6280558076197502873266350247074570566905776701167795489 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G008082P00AtanP4 : Rat := ((11587710801707487787778391430569209802653040294712673846195213472204036481 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G008082P00AtanP5 : Rat := ((21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G008082P00AtanP6 : Rat := ((39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G008082P00AtanH6_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 6 0 = q11EdgeS001G008082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P00AtanH5_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 5 1 = q11EdgeS001G008082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1845012921005125729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH6)) = q11EdgeS001G008082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P00AtanDown ^ 2) 5 0 q11EdgeS001G008082P00AtanH6 q11EdgeS001G008082P00AtanH5 q11EdgeS001G008082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_294ab59d23733bbf : q11EdgeS001G008082P00AtanH4 = N3.frac (1179082064691134382373) (((9 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanH4_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 4 2 = q11EdgeS001G008082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH4 = N3.frac (1179082064691134382373) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_294ab59d23733bbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1845012921005125729 : Int) * (1 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (-167728447364102339 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH5) = N3.frac (-167728447364102339) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 70 : Nat) : Int) + (-167728447364102339 : Int) * 9) * (((9 * 2 ^ 70 : Nat) : Int) : Int) = (1179082064691134382373 : Int) * 9 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH5)) = N3.frac (1179082064691134382373) (((9 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1179082064691134382373 : Int) * ((9 * 2 ^ 70 : Nat) : Int) = (1179082064691134382373 : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH5)) = q11EdgeS001G008082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P00AtanDown ^ 2) 4 1 q11EdgeS001G008082P00AtanH5 q11EdgeS001G008082P00AtanH4 q11EdgeS001G008082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7f00e674e568222d : q11EdgeS001G008082P00AtanH3 = N3.frac (12528941222663511705860536180309145962489565) (((63 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanH3_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 3 3 = q11EdgeS001G008082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH3 = N3.frac (12528941222663511705860536180309145962489565) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7f00e674e568222d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P00AtanH4 = N3.frac (1179082064691134382373) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_294ab59d23733bbf
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1845012921005125729 : Int) * (1179082064691134382373 : Int) * (((9 * 2 ^ 140 : Nat) : Int) : Int) = (-2175421644280544464757906865079626374917 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH4) = N3.frac (-2175421644280544464757906865079626374917) (((9 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 140 : Nat) : Int) + (-2175421644280544464757906865079626374917 : Int) * 7) * (((63 * 2 ^ 140 : Nat) : Int) : Int) = (12528941222663511705860536180309145962489565 : Int) * 7 * ((9 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH4)) = N3.frac (12528941222663511705860536180309145962489565) (((63 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (12528941222663511705860536180309145962489565 : Int) * ((63 * 2 ^ 140 : Nat) : Int) = (12528941222663511705860536180309145962489565 : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH4)) = q11EdgeS001G008082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P00AtanDown ^ 2) 3 2 q11EdgeS001G008082P00AtanH4 q11EdgeS001G008082P00AtanH3 q11EdgeS001G008082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc0923c668107a8a : q11EdgeS001G008082P00AtanH2 = N3.frac (103551206819024340970313499788633827169434743592060058737584779087) (((315 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanH2_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 2 4 = q11EdgeS001G008082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH2 = N3.frac (103551206819024340970313499788633827169434743592060058737584779087) (((315 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fc0923c668107a8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P00AtanH3 = N3.frac (12528941222663511705860536180309145962489565) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7f00e674e568222d
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1845012921005125729 : Int) * (12528941222663511705860536180309145962489565 : Int) * (((63 * 2 ^ 210 : Nat) : Int) : Int) = (-23116058442327937089911742495850928895523188571094530675517885 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH3) = N3.frac (-23116058442327937089911742495850928895523188571094530675517885) (((63 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 210 : Nat) : Int) + (-23116058442327937089911742495850928895523188571094530675517885 : Int) * 5) * (((315 * 2 ^ 210 : Nat) : Int) : Int) = (103551206819024340970313499788633827169434743592060058737584779087 : Int) * 5 * ((63 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH3)) = N3.frac (103551206819024340970313499788633827169434743592060058737584779087) (((315 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (103551206819024340970313499788633827169434743592060058737584779087 : Int) * ((315 * 2 ^ 210 : Nat) : Int) = (103551206819024340970313499788633827169434743592060058737584779087 : Int) * ((315 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH3)) = q11EdgeS001G008082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P00AtanDown ^ 2) 2 3 q11EdgeS001G008082P00AtanH3 q11EdgeS001G008082P00AtanH2 q11EdgeS001G008082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a426eb7e0c83505 : q11EdgeS001G008082P00AtanH1 = N3.frac (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057) (((315 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanH1_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 1 5 = q11EdgeS001G008082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH1 = N3.frac (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057) (((315 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0a426eb7e0c83505
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P00AtanH2 = N3.frac (103551206819024340970313499788633827169434743592060058737584779087) (((315 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fc0923c668107a8a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1845012921005125729 : Int) * (103551206819024340970313499788633827169434743592060058737584779087 : Int) * (((315 * 2 ^ 280 : Nat) : Int) : Int) = (-191053314566773993127515355346977604110246052471976120957700252161258524819124829423 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((315 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH2) = N3.frac (-191053314566773993127515355346977604110246052471976120957700252161258524819124829423) (((315 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 280 : Nat) : Int) + (-191053314566773993127515355346977604110246052471976120957700252161258524819124829423 : Int) * 3) * (((315 * 2 ^ 280 : Nat) : Int) : Int) = (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057 : Int) * 3 * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH2)) = N3.frac (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057) (((315 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057 : Int) * ((315 * 2 ^ 280 : Nat) : Int) = (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057 : Int) * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH2)) = q11EdgeS001G008082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P00AtanDown ^ 2) 1 4 q11EdgeS001G008082P00AtanH2 q11EdgeS001G008082P00AtanH1 q11EdgeS001G008082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7043316e280bb91b : q11EdgeS001G008082P00AtanH0 = N3.frac (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007) (((315 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanH0_exact : hsum (-q11EdgeS001G008082P00AtanDown ^ 2) 0 6 = q11EdgeS001G008082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge8 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (-1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P00AtanH0 = N3.frac (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007) (((315 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7043316e280bb91b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P00AtanH1 = N3.frac (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057) (((315 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0a426eb7e0c83505
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1845012921005125729 : Int) * (203789180369134778453415984861122507593342472048002673610482602770423691421727767479057 : Int) * (((315 * 2 ^ 350 : Nat) : Int) : Int) = (-375993670942097783948729193495538666536303691116370180769794259853344892698620432200751163143369659357553 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH1) = N3.frac (-375993670942097783948729193495538666536303691116370180769794259853344892698620432200751163143369659357553) (((315 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 350 : Nat) : Int) + (-375993670942097783948729193495538666536303691116370180769794259853344892698620432200751163143369659357553 : Int) * 1) * (((315 * 2 ^ 350 : Nat) : Int) : Int) = (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007 : Int) * 1 * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH1)) = N3.frac (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007) (((315 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007 : Int) * ((315 * 2 ^ 350 : Nat) : Int) = (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007 : Int) * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P00AtanDown ^ 2)) * q11EdgeS001G008082P00AtanH1)) = q11EdgeS001G008082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P00AtanDown ^ 2) 0 5 q11EdgeS001G008082P00AtanH1 q11EdgeS001G008082P00AtanH0 q11EdgeS001G008082P00AtanH1_exact hBridge33
theorem q11EdgeS001G008082P00AtanP0_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4733daaaee6dc31f : q11EdgeS001G008082P00AtanP1 = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanP1_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP1 = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_4733daaaee6dc31f
  have hBridge2 : q11EdgeS001G008082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge10 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1845012921005125729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00AtanP0 * (q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1845012921005125729 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1845012921005125729 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P00AtanP0 * (q11EdgeS001G008082P00AtanDown ^ 2)) = q11EdgeS001G008082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00AtanDown ^ 2) 0 q11EdgeS001G008082P00AtanP0 q11EdgeS001G008082P00AtanP1 q11EdgeS001G008082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f084ea9377e1e33 : q11EdgeS001G008082P00AtanP2 = N3.frac (3404072678675866313469115091097781441) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanP2_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP2 = N3.frac (3404072678675866313469115091097781441) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9f084ea9377e1e33
  have hBridge2 : q11EdgeS001G008082P00AtanP1 = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_4733daaaee6dc31f
  have hBridge3 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge10 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1845012921005125729 : Int) * (1845012921005125729 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (3404072678675866313469115091097781441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00AtanP1 * (q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (3404072678675866313469115091097781441) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3404072678675866313469115091097781441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (3404072678675866313469115091097781441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P00AtanP1 * (q11EdgeS001G008082P00AtanDown ^ 2)) = q11EdgeS001G008082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00AtanDown ^ 2) 1 q11EdgeS001G008082P00AtanP1 q11EdgeS001G008082P00AtanP2 q11EdgeS001G008082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90fa7914e9ecd14e : q11EdgeS001G008082P00AtanP3 = N3.frac (6280558076197502873266350247074570566905776701167795489) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanP3_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP3 = N3.frac (6280558076197502873266350247074570566905776701167795489) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_90fa7914e9ecd14e
  have hBridge2 : q11EdgeS001G008082P00AtanP2 = N3.frac (3404072678675866313469115091097781441) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9f084ea9377e1e33
  have hBridge3 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge10 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3404072678675866313469115091097781441 : Int) * (1845012921005125729 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (6280558076197502873266350247074570566905776701167795489 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00AtanP2 * (q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (6280558076197502873266350247074570566905776701167795489) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6280558076197502873266350247074570566905776701167795489 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (6280558076197502873266350247074570566905776701167795489 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P00AtanP2 * (q11EdgeS001G008082P00AtanDown ^ 2)) = q11EdgeS001G008082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00AtanDown ^ 2) 2 q11EdgeS001G008082P00AtanP2 q11EdgeS001G008082P00AtanP3 q11EdgeS001G008082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0527a3dc62a78fa : q11EdgeS001G008082P00AtanP4 = N3.frac (11587710801707487787778391430569209802653040294712673846195213472204036481) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanP4_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP4 = N3.frac (11587710801707487787778391430569209802653040294712673846195213472204036481) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a0527a3dc62a78fa
  have hBridge2 : q11EdgeS001G008082P00AtanP3 = N3.frac (6280558076197502873266350247074570566905776701167795489) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_90fa7914e9ecd14e
  have hBridge3 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge10 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6280558076197502873266350247074570566905776701167795489 : Int) * (1845012921005125729 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (11587710801707487787778391430569209802653040294712673846195213472204036481 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00AtanP3 * (q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (11587710801707487787778391430569209802653040294712673846195213472204036481) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11587710801707487787778391430569209802653040294712673846195213472204036481 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (11587710801707487787778391430569209802653040294712673846195213472204036481 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P00AtanP3 * (q11EdgeS001G008082P00AtanDown ^ 2)) = q11EdgeS001G008082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00AtanDown ^ 2) 3 q11EdgeS001G008082P00AtanP3 q11EdgeS001G008082P00AtanP4 q11EdgeS001G008082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ec299f4efa555aa : q11EdgeS001G008082P00AtanP5 = N3.frac (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanP5_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP5 = N3.frac (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3ec299f4efa555aa
  have hBridge2 : q11EdgeS001G008082P00AtanP4 = N3.frac (11587710801707487787778391430569209802653040294712673846195213472204036481) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a0527a3dc62a78fa
  have hBridge3 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge10 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11587710801707487787778391430569209802653040294712673846195213472204036481 : Int) * (1845012921005125729 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00AtanP4 * (q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P00AtanP4 * (q11EdgeS001G008082P00AtanDown ^ 2)) = q11EdgeS001G008082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00AtanDown ^ 2) 4 q11EdgeS001G008082P00AtanP4 q11EdgeS001G008082P00AtanP5 q11EdgeS001G008082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_838598f24c8bd92d : q11EdgeS001G008082P00AtanP6 = N3.frac (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanP6_exact : (q11EdgeS001G008082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P00AtanP6 = N3.frac (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_838598f24c8bd92d
  have hBridge2 : q11EdgeS001G008082P00AtanP5 = N3.frac (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3ec299f4efa555aa
  have hBridge3 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1358312527 : Int) * (1358312527 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1845012921005125729 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P00AtanDown ^ 2) = (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanDown) := pow_two q11EdgeS001G008082P00AtanDown
  have hBridge10 : (q11EdgeS001G008082P00AtanDown ^ 2) = N3.frac (1845012921005125729) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21379476154020979296200763393666828017183739508871074194265712843570706001156037924707719649 : Int) * (1845012921005125729 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P00AtanP5 * (q11EdgeS001G008082P00AtanDown ^ 2)) = N3.frac (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P00AtanP5 * (q11EdgeS001G008082P00AtanDown ^ 2)) = q11EdgeS001G008082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P00AtanDown ^ 2) 5 q11EdgeS001G008082P00AtanP5 q11EdgeS001G008082P00AtanP6 q11EdgeS001G008082P00AtanP5_exact hBridge19
def q11EdgeS001G008082P00AtanSeries : QI := ⟨((1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Rat) / (315 * 2 ^ 455)), ((1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Rat) / (315 * 2 ^ 455))⟩
def q11EdgeS001G008082P00AtanShifted : QI := ⟨((1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Rat) / (315 * 2 ^ 455)), ((1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Rat) / (315 * 2 ^ 455))⟩
def q11EdgeS001G008082P00AtanPositive : QI := ⟨((855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707 : Rat) / (6008148193359375 * 2 ^ 455)), ((855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549 : Rat) / (6008148193359375 * 2 ^ 455))⟩
def q11EdgeS001G008082P00AtanValue : QI := ⟨((841832723401 : Rat) / 549755813888), ((420916361701 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_afd91ab338979ed9 : q11EdgeS001G008082P00AtanSeries.lo = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91d91ad75a8e5cc2 : q11EdgeS001G008082P00AtanSeries.hi = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanSeries_exact : atser q11EdgeS001G008082P00AtanRatio = q11EdgeS001G008082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P00AtanRatio q11EdgeS001G008082P00AtanDown q11EdgeS001G008082P00AtanUp q11EdgeS001G008082P00AtanH0 q11EdgeS001G008082P00AtanP6 q11EdgeS001G008082P00AtanSeries
    q11EdgeS001G008082P00AtanDown_exact q11EdgeS001G008082P00AtanUp_exact q11EdgeS001G008082P00AtanH0_exact q11EdgeS001G008082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00AtanDown = N3.frac (1358312527) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G008082P00AtanUp = N3.frac (43466000865) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082P00AtanH0 = N3.frac (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007) (((315 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7043316e280bb91b
  have hBridge7 : q11EdgeS001G008082P00AtanP6 = N3.frac (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_838598f24c8bd92d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1358312527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1358312527 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (1358312527 : Int) * (722076070365930428373459852826661847684381667896892183796570690147027361075174094109855093066546221605349007 : Int) * (((315 * 2 ^ 385 : Nat) : Int) : Int) = (980804971824976774870146752426031147302661561753502397619268388067742736360161160735293087067040577431063606415110689 : Int) * 34359738368 * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanH0) = N3.frac (980804971824976774870146752426031147302661561753502397619268388067742736360161160735293087067040577431063606415110689) (((315 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1358312527 : Int) * (39445409748489678307491368471566043103537865901671017203498970525922303747253093739552367437966358904128749121 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (53579194194021449375265683739300999655357441273085892900345159896964043408592919065939256063496600704056071951894538767 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) = N3.frac (53579194194021449375265683739300999655357441273085892900345159896964043408592919065939256063496600704056071951894538767) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (53579194194021449375265683739300999655357441273085892900345159896964043408592919065939256063496600704056071951894538767 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (4121476476463188413481975672253923050412110867160453300026550761304926416045609158918404312576661592619697842453426059 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) / (13 : Rat)) = N3.frac (4121476476463188413481975672253923050412110867160453300026550761304926416045609158918404312576661592619697842453426059) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((980804971824976774870146752426031147302661561753502397619268388067742736360161160735293087067040577431063606415110689 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (4121476476463188413481975672253923050412110867160453300026550761304926416045609158918404312576661592619697842453426059 : Int) * ((315 * 2 ^ 385 : Nat) : Int)) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * ((315 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanH0) - ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) / (13 : Rat))) = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((980804971824976774870146752426031147302661561753502397619268388067742736360161160735293087067040577431063606415110689 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (4121476476463188413481975672253923050412110867160453300026550761304926416045609158918404312576661592619697842453426059 : Int) * ((315 * 2 ^ 385 : Nat) : Int)) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1157930131294544261646283118228411182615449819795907770000954754712376305151997823326263493719452752805794477807423261865945687777553907721 : Int) * ((315 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanH0) + ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) / (13 : Rat))) = N3.frac (1157930131294544261646283118228411182615449819795907770000954754712376305151997823326263493719452752805794477807423261865945687777553907721) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43466000865 : Int) * 34359738368 - (1358312527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G008082P00AtanUp - q11EdgeS001G008082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((1157930131294544261646283118228411182615449819795907770000954754712376305151997823326263493719452752805794477807423261865945687777553907721 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 455 : Nat) : Int)) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * ((315 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanH0) + ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P00AtanUp - q11EdgeS001G008082P00AtanDown)) = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P00AtanSeries.lo = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_afd91ab338979ed9
  have hBridge52 : q11EdgeS001G008082P00AtanSeries.hi = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_91d91ad75a8e5cc2
  have hInt53 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanH0) - ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) / (13 : Rat))) = q11EdgeS001G008082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanH0) + ((q11EdgeS001G008082P00AtanDown * q11EdgeS001G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P00AtanUp - q11EdgeS001G008082P00AtanDown)) = q11EdgeS001G008082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef8c0763c14b18c4 : q11EdgeS001G008082P00AtanShifted.lo = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05452095c6e6d9bf : q11EdgeS001G008082P00AtanShifted.hi = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanShifted_exact : atanS q11EdgeS001G008082P00AtanReduced = q11EdgeS001G008082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P00AtanReduced q11EdgeS001G008082P00AtanRatio q11EdgeS001G008082P00AtanIndex q11EdgeS001G008082P00AtanSeries q11EdgeS001G008082P00AtanShifted
    q11EdgeS001G008082P00AtanIndex_exact q11EdgeS001G008082P00AtanRatio_exact q11EdgeS001G008082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00AtanSeries.lo = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_afd91ab338979ed9
  have hBridge5 : q11EdgeS001G008082P00AtanSeries.hi = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_91d91ad75a8e5cc2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 455 : Nat) : Int) + (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * 1) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * 1 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P00AtanSeries.lo) = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 455 : Nat) : Int) + (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * 1) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * 1 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P00AtanSeries.hi) = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P00AtanShifted.lo = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ef8c0763c14b18c4
  have hBridge17 : q11EdgeS001G008082P00AtanShifted.hi = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_05452095c6e6d9bf
  have hInt18 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P00AtanSeries.lo) = q11EdgeS001G008082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P00AtanSeries.hi) = q11EdgeS001G008082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21d851588de0c12f : q11EdgeS001G008082P00AtanPositive.lo = N3.frac (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a11c411487d015d0 : q11EdgeS001G008082P00AtanPositive.hi = N3.frac (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P00AtanPositive_exact : atanP q11EdgeS001G008082P00AtanMagnitude = q11EdgeS001G008082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P00AtanMagnitude q11EdgeS001G008082P00AtanReduced q11EdgeS001G008082P00AtanShifted q11EdgeS001G008082P00AtanPositive
    q11EdgeS001G008082P00AtanReduced_exact q11EdgeS001G008082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00AtanMagnitude = N3.frac (2694807130892924771799) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (2694807130892924771799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2588275752667924771798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P00AtanShifted.lo = N3.frac (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ef8c0763c14b18c4
  have hBridge24 : q11EdgeS001G008082P00AtanShifted.hi = N3.frac (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_05452095c6e6d9bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((315 * 2 ^ 455 : Nat) : Int) - (1157930131321198038307905941738152407835331148121789046818074573473933344577461864828911567183124381770723798092478139534794629584381509641 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) = (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707 : Int) * 100000000000000000000 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P00AtanShifted.hi) = N3.frac (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt42 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((315 * 2 ^ 455 : Nat) : Int) - (1157930131294544259049752938056602482121805146275936248241324908401290726135270843704159851610718982687199760884126458515536047031895490551 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) = (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549 : Int) * 200000000000000000000 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P00AtanShifted.lo) = N3.frac (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P00AtanPositive.lo = N3.frac (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_21d851588de0c12f
  have hBridge46 : q11EdgeS001G008082P00AtanPositive.hi = N3.frac (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a11c411487d015d0
  have hInt47 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) = (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P00AtanShifted.hi) = q11EdgeS001G008082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) = (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P00AtanShifted.lo) = q11EdgeS001G008082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P00AtanValue_exact : atanI q11EdgeS001G008082P00AtanArgument = q11EdgeS001G008082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P00AtanArgument q11EdgeS001G008082P00AtanMagnitude q11EdgeS001G008082P00AtanPositive q11EdgeS001G008082P00AtanValue
    q11EdgeS001G008082P00AtanMagnitude_exact q11EdgeS001G008082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00AtanArgument = N3.frac (2694807130892924771799) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (2694807130892924771799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694807130892924771799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P00AtanPositive.lo = N3.frac (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_21d851588de0c12f
  have hBridge10 : q11EdgeS001G008082P00AtanPositive.hi = N3.frac (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a11c411487d015d0
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1683665446802 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) ≤ (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307677903210967431651055144982659690988107833904761118114511185979466105875367386113777665690756982558632953512974176153716243949558173787652135040581632 rfl
  have hInt13 : (855942588652927061779597304250589083928509742564543478547116456208829838871011865411199846851053628288129886415282072373148747728723111920994883779519707 : Int) * 1099511627776 < ((1683665446802 : Int)+1) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251292307123788844039953154540585983624677880491003503439857497472441549778246739491081174579837556385801114616844783927004946267760226212347864959418367 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P00AtanPositive.lo) = N3.frac (1683665446802) 1099511627776 := root129_rdn_cert (1683665446802 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1683665446804 : Int)-1) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) < (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307677960737123264945049596325398607683309084138549929310199604667318925691131664070636882714194780613015240022611600566741297211263174846951540888961023 rfl
  have hInt17 : (855942588653435442276665398322922310606371331643753273787565288976072383796605040255551970036327111954093710745273344647858607708511115471741812484512549 : Int) * 1099511627776 ≤ (1683665446804 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 251292249597633010745958703197847066929476630257214692244169078784588729962482461534221957556399758331418828107207359513979893006055225153048459111038976 rfl
  have hBridge18 : (rup q11EdgeS001G008082P00AtanPositive.hi) = N3.frac (1683665446804) 1099511627776 := root129_rup_cert (1683665446804 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P00AtanValue.lo = N3.frac (841832723401) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G008082P00AtanValue.hi = N3.frac (420916361701) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683665446802 : Int) * 549755813888 = (841832723401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P00AtanPositive.lo) = q11EdgeS001G008082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683665446804 : Int) * 274877906944 = (420916361701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P00AtanPositive.hi) = q11EdgeS001G008082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P00 : EV := ⟨⟨((-203434772899 : Rat) / 549755813888), ((-203434772897 : Rat) / 549755813888)⟩, ⟨((843962894433 : Rat) / 1099511627776), ((421981447217 : Rat) / 549755813888)⟩, ⟨((841832723401 : Rat) / 549755813888), ((420916361701 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G008082P00AtU_exact : edge q11EdgeS001G008082P00U q11EdgeS001G008082Y = q11EdgeS001G008082P00 := by
  refine q11Edge082_exact q11EdgeS001G008082P00U q11EdgeS001G008082Y q11EdgeS001G008082P00LogArgument q11EdgeS001G008082P00AtanArgument q11EdgeS001G008082P00LogValue q11EdgeS001G008082P00AtanValue q11EdgeS001G008082P00
    q11EdgeS001G008082P00LogArgument_exact q11EdgeS001G008082P00AtanArgument_exact q11EdgeS001G008082P00LogValue_exact q11EdgeS001G008082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P00U = N3.frac (2694807130892924771799) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (2694807130892924771799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694807130892924771799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P00LogValue.lo = N3.frac (843962894433) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G008082P00LogValue.hi = N3.frac (421981447217) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (843962894433 : Int) * (1099511627776 : Int) = (843962894433 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) = N3.frac (843962894433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (421981447217 : Int) * (549755813888 : Int) = (421981447217 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) = N3.frac (421981447217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P00AtanValue.lo = N3.frac (841832723401) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G008082P00AtanValue.hi = N3.frac (420916361701) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((843962894433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255548733343 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255548733343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2694807130892924771799 : Int) * (-255548733343 : Int) * (1376293127023238350319260794880000 : Int) = (-688654548903370929993821777394057 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) - (1 : Rat))) = N3.frac (-688654548903370929993821777394057) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (841832723401 : Int) * (2150458010973809922373844992 : Int) = (280255000808792935447578125 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.lo) = N3.frac (280255000808792935447578125) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-688654548903370929993821777394057 : Int) * 2150458010973809922373844992 + (280255000808792935447578125 : Int) * 1376293127023238350319260794880000) * (1376293127023238350319260794880000 : Int) = (-509291348385743451307371777394057 : Int) * 1376293127023238350319260794880000 * 2150458010973809922373844992 := rfl
  have hBridge57 : ((q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.lo)) = N3.frac (-509291348385743451307371777394057) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((421981447217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127774366671 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127774366671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688146563511619175159630397440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2694807130892924771799 : Int) * (-127774366671 : Int) * (688146563511619175159630397440000 : Int) = (-344327274450338061431464426311129 : Int) * 1251731307114131005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) - (1 : Rat))) = N3.frac (-344327274450338061431464426311129) (688146563511619175159630397440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075229005486904961186922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (420916361701 : Int) * (1075229005486904961186922496 : Int) = (140127500404562923002265625 : Int) * 250346261422826201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.hi) = N3.frac (140127500404562923002265625) (1075229005486904961186922496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688146563511619175159630397440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075229005486904961186922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688146563511619175159630397440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-344327274450338061431464426311129 : Int) * 1075229005486904961186922496 + (140127500404562923002265625 : Int) * 688146563511619175159630397440000) * (688146563511619175159630397440000 : Int) = (-254645674191417790710014426311129 : Int) * 688146563511619175159630397440000 * 1075229005486904961186922496 := rfl
  have hBridge77 : ((q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.hi)) = N3.frac (-254645674191417790710014426311129) (688146563511619175159630397440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376293127023238350319260794880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-406869545798 : Int) * 1376293127023238350319260794880000 ≤ (-509291348385743451307371777394057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011415286591909632992112455712768 rfl
  have hInt80 : (-509291348385743451307371777394057 : Int) * 1099511627776 < ((-406869545798 : Int)+1) * 1376293127023238350319260794880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364877840431328717327148339167231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.lo))) = N3.frac (-406869545798) 1099511627776 := root129_rdn_cert (-406869545798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688146563511619175159630397440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-406869545794 : Int)-1) * 688146563511619175159630397440000 < (-254645674191417790710014426311129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39886329357713768695880950480895 rfl
  have hInt84 : (-254645674191417790710014426311129 : Int) * 1099511627776 ≤ (-406869545794 : Int) * 688146563511619175159630397440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648260234153905406463749446959104 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.hi))) = N3.frac (-406869545794) 1099511627776 := root129_rup_cert (-406869545794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P00.g.lo = N3.frac (-203434772899) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-406869545798 : Int) * 549755813888 = (-203434772899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.lo))) = q11EdgeS001G008082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P00.g.hi = N3.frac (-203434772897) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-406869545794 : Int) * 549755813888 = (-203434772897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P00AtanValue.hi))) = q11EdgeS001G008082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P00.l.lo = N3.frac (843962894433) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843962894433 : Int) * 1099511627776 = (843962894433 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.lo) = q11EdgeS001G008082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P00.l.hi = N3.frac (421981447217) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (421981447217 : Int) * 549755813888 = (421981447217 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P00LogValue.hi) = q11EdgeS001G008082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P00.a.lo = N3.frac (841832723401) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841832723401 : Int) * 549755813888 = (841832723401 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G008082P00AtanValue.lo = q11EdgeS001G008082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P00.a.hi = N3.frac (420916361701) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (420916361701 : Int) * 274877906944 = (420916361701 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G008082P00AtanValue.hi = q11EdgeS001G008082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P00_exact : edge (q11EdgeS001G008082X - pinnedEdge 0) q11EdgeS001G008082Y = q11EdgeS001G008082P00 := by
  rw [q11EdgeS001G008082P00U_exact]
  exact q11EdgeS001G008082P00AtU_exact

end Li2Lean.P0.Q11Data
end
