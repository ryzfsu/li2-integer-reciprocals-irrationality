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
def q11EdgeS001G008082P02U : Rat := ((2381874304114392020549 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082P02LogArgument : Rat := ((5684674135146937248820316680157282838261401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082P02AtanArgument : Rat := ((2381874304114392020549 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082P02U_exact : q11EdgeS001G008082X - pinnedEdge 2 = q11EdgeS001G008082P02U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (16 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (2381874304114392020549 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 2) = N3.frac (2381874304114392020549) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P02U = N3.frac (2381874304114392020549) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2381874304114392020549 : Int) * 1251731307114131005000 = (2381874304114392020549 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 2) = q11EdgeS001G008082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P02LogArgument_exact : q11EdgeS001G008082P02U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P02LogArgument := by
  have hBridge1 : q11EdgeS001G008082P02U = N3.frac (2381874304114392020549) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381874304114392020549 : Int) * (2381874304114392020549 : Int) * (1566831265209650953128772956302310025000000 : Int) = (5673325200600419244669691680157282838261401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082P02U * q11EdgeS001G008082P02U) = N3.frac (5673325200600419244669691680157282838261401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02U ^ 2) = (q11EdgeS001G008082P02U * q11EdgeS001G008082P02U) := pow_two q11EdgeS001G008082P02U
  have hBridge8 : (q11EdgeS001G008082P02U ^ 2) = N3.frac (5673325200600419244669691680157282838261401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5673325200600419244669691680157282838261401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (5684674135146937248820316680157282838261401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P02U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (5684674135146937248820316680157282838261401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P02LogArgument = N3.frac (5684674135146937248820316680157282838261401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5684674135146937248820316680157282838261401 : Int) * 1566831265209650953128772956302310025000000 = (5684674135146937248820316680157282838261401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P02U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P02AtanArgument_exact : q11EdgeS001G008082P02U / q11EdgeS001G008082Y = q11EdgeS001G008082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P02U = N3.frac (2381874304114392020549) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2381874304114392020549 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (2381874304114392020549 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P02U / q11EdgeS001G008082Y) = N3.frac (2381874304114392020549) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P02AtanArgument = N3.frac (2381874304114392020549) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2381874304114392020549 : Int) * 106531378225000000000 = (2381874304114392020549 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P02U / q11EdgeS001G008082Y) = q11EdgeS001G008082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P02LogK : Int := 2
def q11EdgeS001G008082P02LogDown : Rat := ((62330871335 : Rat) / 68719476736)
def q11EdgeS001G008082P02LogUp : Rat := ((997293941361 : Rat) / 1099511627776)
def q11EdgeS001G008082P02LogY : Rat := ((-6388605401 : Rat) / 131050348071)
theorem q11EdgeS001G008082P02LogK_exact : logRed q11EdgeS001G008082P02LogArgument = q11EdgeS001G008082P02LogK := by
  have hBridge1 : q11EdgeS001G008082P02LogArgument = N3.frac (5684674135146937248820316680157282838261401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-644828652255319849432325475089811777301399 : Int) * 5684674135146937248820316680157282838261401 + (2339524901289860262597598077222435952091949 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P02LogArgument.num = (5684674135146937248820316680157282838261401 : Int) ∧ q11EdgeS001G008082P02LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (-644828652255319849432325475089811777301399) (2339524901289860262597598077222435952091949) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5684674135146937248820316680157282838261401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5684674135146937248820316680157282838261401 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5684674135146937248820316680157282838261401 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5684674135146937248820316680157282838261401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (5684674135146937248820316680157282838261401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P02LogArgument / pow2z (2 : Int)) = N3.frac (5684674135146937248820316680157282838261401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5684674135146937248820316680157282838261401 : Int) * 3 ≤ (4 : Int) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8015277837913603503599417260365111885215797 rfl
  have hBridge42 : (q11EdgeS001G008082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6267325060838603812515091825209240100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6267325060838603812515091825209240099999999 rfl
  have hInt45 : (2 : Int) * 6267325060838603812515091825209240100000000 ≤ (5684674135146937248820316680157282838261401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4519372283763604121430766390053368314784203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5684674135146937248820316680157282838261401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G008082P02LogDown_exact : rdn (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK) = q11EdgeS001G008082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogArgument = N3.frac (5684674135146937248820316680157282838261401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5684674135146937248820316680157282838261401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (5684674135146937248820316680157282838261401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK) = N3.frac (5684674135146937248820316680157282838261401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6267325060838603812515091825209240100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997293941360 : Int) * 6267325060838603812515091825209240100000000 ≤ (5684674135146937248820316680157282838261401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3501004368655107894299147178461811300274176 rfl
  have hInt18 : (5684674135146937248820316680157282838261401 : Int) * 1099511627776 < ((997293941360 : Int)+1) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2766320692183495918215944646747428799725823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK)) = N3.frac (997293941360) 1099511627776 := root129_rdn_cert (997293941360 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P02LogDown = N3.frac (62330871335) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997293941360 : Int) * 68719476736 = (62330871335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK)) = q11EdgeS001G008082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P02LogUp_exact : rup (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK) = q11EdgeS001G008082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogArgument = N3.frac (5684674135146937248820316680157282838261401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6267325060838603812515091825209240100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5684674135146937248820316680157282838261401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (5684674135146937248820316680157282838261401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK) = N3.frac (5684674135146937248820316680157282838261401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6267325060838603812515091825209240100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997293941361 : Int)-1) * 6267325060838603812515091825209240100000000 < (5684674135146937248820316680157282838261401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3501004368655107894299147178461811300274175 rfl
  have hInt18 : (5684674135146937248820316680157282838261401 : Int) * 1099511627776 ≤ (997293941361 : Int) * 6267325060838603812515091825209240100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2766320692183495918215944646747428799725824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK)) = N3.frac (997293941361) 1099511627776 := root129_rup_cert (997293941361 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P02LogUp = N3.frac (997293941361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997293941361 : Int) * 1099511627776 = (997293941361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P02LogArgument / pow2z q11EdgeS001G008082P02LogK)) = q11EdgeS001G008082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P02LogY_exact : logCoordinate q11EdgeS001G008082P02LogDown = q11EdgeS001G008082P02LogY := by
  have hBridge1 : q11EdgeS001G008082P02LogDown = N3.frac (62330871335) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((62330871335 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-6388605401 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P02LogDown - (1 : Rat)) = N3.frac (-6388605401) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((62330871335 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (131050348071 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P02LogDown + (1 : Rat)) = N3.frac (131050348071) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6388605401 : Int) * 68719476736 * (131050348071 : Int) = (-6388605401 : Int) * 68719476736 * (131050348071 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P02LogDown - (1 : Rat)) / (q11EdgeS001G008082P02LogDown + (1 : Rat))) = N3.frac (-6388605401) (131050348071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P02LogDown = ((q11EdgeS001G008082P02LogDown - (1 : Rat)) / (q11EdgeS001G008082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P02LogDown = N3.frac (-6388605401) (131050348071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt23 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6388605401 : Int) * 131050348071 = (-6388605401 : Int) * 131050348071 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P02LogDown = q11EdgeS001G008082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P02LogH0 : Rat := ((191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284 : Rat) / 191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795)
def q11EdgeS001G008082P02LogH1 : Rat := ((3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289 : Rat) / 11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995)
def q11EdgeS001G008082P02LogH2 : Rat := ((130237632383801091285242469625930845221833011819837737807492895483424 : Rat) / 650082608222250360122833937416761015419759784396743788256047797063195)
def q11EdgeS001G008082P02LogH3 : Rat := ((1083496976708778261777547807510326629476278557 : Rat) / 7570458543325531068551937790787127889885774479)
def q11EdgeS001G008082P02LogH4 : Rat := ((7010498501317035739580 : Rat) / 62972043674944262543817)
def q11EdgeS001G008082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P02LogP1 : Rat := ((40814278969686370801 : Rat) / 17174193729530253421041)
def q11EdgeS001G008082P02LogP2 : Rat := ((1665805367815383161657851073214465381601 : Rat) / 294952930259436275398127446394303684021523681)
def q11EdgeS001G008082P02LogP3 : Rat := ((67988644991218062614146302392020245379917176098125249032401 : Rat) / 5065578765368184624333770940909826094179946371922678869527645171921)
def q11EdgeS001G008082P02LogP4 : Rat := ((2774907523442543983367003571209886045935772167213213133383140015651262549323201 : Rat) / 86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761)
def q11EdgeS001G008082P02LogP5 : Rat := ((113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001 : Rat) / 1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201)
def q11EdgeS001G008082P02LogP6 : Rat := ((4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801 : Rat) / 25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241)
theorem q11EdgeS001G008082P02LogH6_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 6 0 = q11EdgeS001G008082P02LogH6 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P02LogH5_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 5 1 = q11EdgeS001G008082P02LogH5 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40814278969686370801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17174193729530253421041 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH6)) = q11EdgeS001G008082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 5 0 q11EdgeS001G008082P02LogH6 q11EdgeS001G008082P02LogH5 q11EdgeS001G008082P02LogH6_exact hBridge32
theorem q11EdgeS001G008082P02LogH4_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 4 2 = q11EdgeS001G008082P02LogH4 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH4 = N3.frac (7010498501317035739580) (62972043674944262543817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188916131024832787631451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40814278969686370801 : Int) * (1 : Int) * (188916131024832787631451 : Int) = (40814278969686370801 : Int) * 17174193729530253421041 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH5) = N3.frac (40814278969686370801) (188916131024832787631451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188916131024832787631451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62972043674944262543817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188916131024832787631451 + (40814278969686370801 : Int) * 9) * (62972043674944262543817 : Int) = (7010498501317035739580 : Int) * 9 * 188916131024832787631451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH5)) = N3.frac (7010498501317035739580) (62972043674944262543817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62972043674944262543817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62972043674944262543817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7010498501317035739580 : Int) * 62972043674944262543817 = (7010498501317035739580 : Int) * 62972043674944262543817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH5)) = q11EdgeS001G008082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 4 1 q11EdgeS001G008082P02LogH5 q11EdgeS001G008082P02LogH4 q11EdgeS001G008082P02LogH5_exact hBridge32
theorem q11EdgeS001G008082P02LogH3_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 3 3 = q11EdgeS001G008082P02LogH3 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH3 = N3.frac (1083496976708778261777547807510326629476278557) (7570458543325531068551937790787127889885774479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P02LogH4 = N3.frac (7010498501317035739580) (62972043674944262543817) := rfl
  have hInt19 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62972043674944262543817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1081494077617933009793133970112446841412253497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40814278969686370801 : Int) * (7010498501317035739580 : Int) * (1081494077617933009793133970112446841412253497 : Int) = (286128441549321712059119628268541152003580 : Int) * 17174193729530253421041 * 62972043674944262543817 := rfl
  have hBridge23 : ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH4) = N3.frac (286128441549321712059119628268541152003580) (1081494077617933009793133970112446841412253497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1081494077617933009793133970112446841412253497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7570458543325531068551937790787127889885774479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1081494077617933009793133970112446841412253497 + (286128441549321712059119628268541152003580 : Int) * 7) * (7570458543325531068551937790787127889885774479 : Int) = (1083496976708778261777547807510326629476278557 : Int) * 7 * 1081494077617933009793133970112446841412253497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH4)) = N3.frac (1083496976708778261777547807510326629476278557) (7570458543325531068551937790787127889885774479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7570458543325531068551937790787127889885774479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7570458543325531068551937790787127889885774479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1083496976708778261777547807510326629476278557 : Int) * 7570458543325531068551937790787127889885774479 = (1083496976708778261777547807510326629476278557 : Int) * 7570458543325531068551937790787127889885774479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH4)) = q11EdgeS001G008082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 3 2 q11EdgeS001G008082P02LogH4 q11EdgeS001G008082P02LogH3 q11EdgeS001G008082P02LogH4_exact hBridge32
theorem q11EdgeS001G008082P02LogH2_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 2 4 = q11EdgeS001G008082P02LogH2 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH2 = N3.frac (130237632383801091285242469625930845221833011819837737807492895483424) (650082608222250360122833937416761015419759784396743788256047797063195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P02LogH3 = N3.frac (1083496976708778261777547807510326629476278557) (7570458543325531068551937790787127889885774479) := rfl
  have hInt19 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7570458543325531068551937790787127889885774479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130016521644450072024566787483352203083951956879348757651209559412639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40814278969686370801 : Int) * (1083496976708778261777547807510326629476278557 : Int) * (130016521644450072024566787483352203083951956879348757651209559412639 : Int) = (44222147870203852135136428515728427576210988097796031256667214157 : Int) * 17174193729530253421041 * 7570458543325531068551937790787127889885774479 := rfl
  have hBridge23 : ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH3) = N3.frac (44222147870203852135136428515728427576210988097796031256667214157) (130016521644450072024566787483352203083951956879348757651209559412639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130016521644450072024566787483352203083951956879348757651209559412639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650082608222250360122833937416761015419759784396743788256047797063195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130016521644450072024566787483352203083951956879348757651209559412639 + (44222147870203852135136428515728427576210988097796031256667214157 : Int) * 5) * (650082608222250360122833937416761015419759784396743788256047797063195 : Int) = (130237632383801091285242469625930845221833011819837737807492895483424 : Int) * 5 * 130016521644450072024566787483352203083951956879348757651209559412639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH3)) = N3.frac (130237632383801091285242469625930845221833011819837737807492895483424) (650082608222250360122833937416761015419759784396743788256047797063195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650082608222250360122833937416761015419759784396743788256047797063195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650082608222250360122833937416761015419759784396743788256047797063195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130237632383801091285242469625930845221833011819837737807492895483424 : Int) * 650082608222250360122833937416761015419759784396743788256047797063195 = (130237632383801091285242469625930845221833011819837737807492895483424 : Int) * 650082608222250360122833937416761015419759784396743788256047797063195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH3)) = q11EdgeS001G008082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 2 3 q11EdgeS001G008082P02LogH3 q11EdgeS001G008082P02LogH2 q11EdgeS001G008082P02LogH3_exact hBridge32
theorem q11EdgeS001G008082P02LogH1_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 1 5 = q11EdgeS001G008082P02LogH1 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH1 = N3.frac (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289) (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P02LogH2 = N3.frac (130237632383801091285242469625930845221833011819837737807492895483424) (650082608222250360122833937416761015419759784396743788256047797063195) := rfl
  have hInt19 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650082608222250360122833937416761015419759784396743788256047797063195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40814278969686370801 : Int) * (130237632383801091285242469625930845221833011819837737807492895483424 : Int) * (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) = (5315555060463917524382134002569376586542221558553848346199917950534984133784623013102624 : Int) * 17174193729530253421041 * 650082608222250360122833937416761015419759784396743788256047797063195 := rfl
  have hBridge23 : ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH2) = N3.frac (5315555060463917524382134002569376586542221558553848346199917950534984133784623013102624) (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 + (5315555060463917524382134002569376586542221558553848346199917950534984133784623013102624 : Int) * 3) * (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) = (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289 : Int) * 3 * 11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH2)) = N3.frac (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289) (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289 : Int) * 11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 = (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289 : Int) * 11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH2)) = q11EdgeS001G008082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 1 4 q11EdgeS001G008082P02LogH2 q11EdgeS001G008082P02LogH1 q11EdgeS001G008082P02LogH2_exact hBridge32
theorem q11EdgeS001G008082P02LogH0_exact : hsum (q11EdgeS001G008082P02LogY ^ 2) 0 6 = q11EdgeS001G008082P02LogH0 := by
  have hBridge1 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt2 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge6 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge8 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P02LogH0 = N3.frac (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284) (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P02LogH1 = N3.frac (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289) (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995) := rfl
  have hInt19 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40814278969686370801 : Int) * (3726863772996212084210605682803250186856170359716153113210708547547376200585426576886331289 : Int) * (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) = (152109257713085299458349872744594091941449932896600022139690532082704490702242540613149608540703520333782292489 : Int) * 17174193729530253421041 * 11164644653807244500058670646402042430808884414472797794593525888790523649354925861619685995 := rfl
  have hBridge23 : ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH1) = N3.frac (152109257713085299458349872744594091941449932896600022139690532082704490702242540613149608540703520333782292489) (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 + (152109257713085299458349872744594091941449932896600022139690532082704490702242540613149608540703520333782292489 : Int) * 1) * (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) = (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284 : Int) * 1 * 191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH1)) = N3.frac (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284) (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284 : Int) * 191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 = (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284 : Int) * 191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P02LogY ^ 2) * q11EdgeS001G008082P02LogH1)) = q11EdgeS001G008082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 0 5 q11EdgeS001G008082P02LogH1 q11EdgeS001G008082P02LogH0 q11EdgeS001G008082P02LogH1_exact hBridge32
theorem q11EdgeS001G008082P02LogP0_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P02LogP0 := by
  have hBridge1 : q11EdgeS001G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P02LogP1_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P02LogP1 := by
  have hBridge1 : q11EdgeS001G008082P02LogP1 = N3.frac (40814278969686370801) (17174193729530253421041) := rfl
  have hBridge2 : q11EdgeS001G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt4 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge8 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge10 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40814278969686370801 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 1 * 17174193729530253421041 := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogP0 * (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40814278969686370801 : Int) * 17174193729530253421041 = (40814278969686370801 : Int) * 17174193729530253421041 := rfl
  have hBridge19 : (q11EdgeS001G008082P02LogP0 * (q11EdgeS001G008082P02LogY ^ 2)) = q11EdgeS001G008082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 0 q11EdgeS001G008082P02LogP0 q11EdgeS001G008082P02LogP1 q11EdgeS001G008082P02LogP0_exact hBridge19
theorem q11EdgeS001G008082P02LogP2_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P02LogP2 := by
  have hBridge1 : q11EdgeS001G008082P02LogP2 = N3.frac (1665805367815383161657851073214465381601) (294952930259436275398127446394303684021523681) := rfl
  have hBridge2 : q11EdgeS001G008082P02LogP1 = N3.frac (40814278969686370801) (17174193729530253421041) := rfl
  have hBridge3 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt4 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge8 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge10 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge9.trans hBridge8
  have hInt11 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (294952930259436275398127446394303684021523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40814278969686370801 : Int) * (40814278969686370801 : Int) * (294952930259436275398127446394303684021523681 : Int) = (1665805367815383161657851073214465381601 : Int) * 17174193729530253421041 * 17174193729530253421041 := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogP1 * (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (1665805367815383161657851073214465381601) (294952930259436275398127446394303684021523681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (294952930259436275398127446394303684021523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (294952930259436275398127446394303684021523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1665805367815383161657851073214465381601 : Int) * 294952930259436275398127446394303684021523681 = (1665805367815383161657851073214465381601 : Int) * 294952930259436275398127446394303684021523681 := rfl
  have hBridge19 : (q11EdgeS001G008082P02LogP1 * (q11EdgeS001G008082P02LogY ^ 2)) = q11EdgeS001G008082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 1 q11EdgeS001G008082P02LogP1 q11EdgeS001G008082P02LogP2 q11EdgeS001G008082P02LogP1_exact hBridge19
theorem q11EdgeS001G008082P02LogP3_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P02LogP3 := by
  have hBridge1 : q11EdgeS001G008082P02LogP3 = N3.frac (67988644991218062614146302392020245379917176098125249032401) (5065578765368184624333770940909826094179946371922678869527645171921) := rfl
  have hBridge2 : q11EdgeS001G008082P02LogP2 = N3.frac (1665805367815383161657851073214465381601) (294952930259436275398127446394303684021523681) := rfl
  have hBridge3 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt4 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge8 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge10 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge9.trans hBridge8
  have hInt11 : (294952930259436275398127446394303684021523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5065578765368184624333770940909826094179946371922678869527645171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1665805367815383161657851073214465381601 : Int) * (40814278969686370801 : Int) * (5065578765368184624333770940909826094179946371922678869527645171921 : Int) = (67988644991218062614146302392020245379917176098125249032401 : Int) * 294952930259436275398127446394303684021523681 * 17174193729530253421041 := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogP2 * (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (67988644991218062614146302392020245379917176098125249032401) (5065578765368184624333770940909826094179946371922678869527645171921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5065578765368184624333770940909826094179946371922678869527645171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5065578765368184624333770940909826094179946371922678869527645171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67988644991218062614146302392020245379917176098125249032401 : Int) * 5065578765368184624333770940909826094179946371922678869527645171921 = (67988644991218062614146302392020245379917176098125249032401 : Int) * 5065578765368184624333770940909826094179946371922678869527645171921 := rfl
  have hBridge19 : (q11EdgeS001G008082P02LogP2 * (q11EdgeS001G008082P02LogY ^ 2)) = q11EdgeS001G008082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 2 q11EdgeS001G008082P02LogP2 q11EdgeS001G008082P02LogP3 q11EdgeS001G008082P02LogP2_exact hBridge19
theorem q11EdgeS001G008082P02LogP4_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P02LogP4 := by
  have hBridge1 : q11EdgeS001G008082P02LogP4 = N3.frac (2774907523442543983367003571209886045935772167213213133383140015651262549323201) (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761) := rfl
  have hBridge2 : q11EdgeS001G008082P02LogP3 = N3.frac (67988644991218062614146302392020245379917176098125249032401) (5065578765368184624333770940909826094179946371922678869527645171921) := rfl
  have hBridge3 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt4 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge8 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge10 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge9.trans hBridge8
  have hInt11 : (5065578765368184624333770940909826094179946371922678869527645171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67988644991218062614146302392020245379917176098125249032401 : Int) * (40814278969686370801 : Int) * (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 : Int) = (2774907523442543983367003571209886045935772167213213133383140015651262549323201 : Int) * 5065578765368184624333770940909826094179946371922678869527645171921 * 17174193729530253421041 := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogP3 * (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (2774907523442543983367003571209886045935772167213213133383140015651262549323201) (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2774907523442543983367003571209886045935772167213213133383140015651262549323201 : Int) * 86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 = (2774907523442543983367003571209886045935772167213213133383140015651262549323201 : Int) * 86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 := rfl
  have hBridge19 : (q11EdgeS001G008082P02LogP3 * (q11EdgeS001G008082P02LogY ^ 2)) = q11EdgeS001G008082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 3 q11EdgeS001G008082P02LogP3 q11EdgeS001G008082P02LogP4 q11EdgeS001G008082P02LogP3_exact hBridge19
theorem q11EdgeS001G008082P02LogP5_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P02LogP5 := by
  have hBridge1 : q11EdgeS001G008082P02LogP5 = N3.frac (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001) (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201) := rfl
  have hBridge2 : q11EdgeS001G008082P02LogP4 = N3.frac (2774907523442543983367003571209886045935772167213213133383140015651262549323201) (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761) := rfl
  have hBridge3 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt4 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge8 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge10 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge9.trans hBridge8
  have hInt11 : (86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2774907523442543983367003571209886045935772167213213133383140015651262549323201 : Int) * (40814278969686370801 : Int) * (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 : Int) = (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001 : Int) * 86997231068627879221236394647288642317991307125762060737092409523043041423544876843789761 * 17174193729530253421041 := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogP4 * (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001) (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001 : Int) * 1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 = (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001 : Int) * 1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 := rfl
  have hBridge19 : (q11EdgeS001G008082P02LogP4 * (q11EdgeS001G008082P02LogY ^ 2)) = q11EdgeS001G008082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 4 q11EdgeS001G008082P02LogP4 q11EdgeS001G008082P02LogP5 q11EdgeS001G008082P02LogP4_exact hBridge19
theorem q11EdgeS001G008082P02LogP6_exact : (q11EdgeS001G008082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P02LogP6 := by
  have hBridge1 : q11EdgeS001G008082P02LogP6 = N3.frac (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801) (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241) := rfl
  have hBridge2 : q11EdgeS001G008082P02LogP5 = N3.frac (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001) (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201) := rfl
  have hBridge3 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hInt4 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge8 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge10 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge9.trans hBridge8
  have hInt11 : (1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113255849776865512879759564856320886847664143913533454865717722396121561557576957370700036478254001 : Int) * (40814278969686370801 : Int) * (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 : Int) = (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801 : Int) * 1494107300305323471351161797784882924910071913859874892643824230854154959246278996676215571552417312325617761201 * 17174193729530253421041 := rfl
  have hBridge15 : (q11EdgeS001G008082P02LogP5 * (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801) (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801 : Int) * 25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 = (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801 : Int) * 25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 := rfl
  have hBridge19 : (q11EdgeS001G008082P02LogP5 * (q11EdgeS001G008082P02LogY ^ 2)) = q11EdgeS001G008082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02LogY ^ 2) 5 q11EdgeS001G008082P02LogP5 q11EdgeS001G008082P02LogP6 q11EdgeS001G008082P02LogP5_exact hBridge19
def q11EdgeS001G008082P02LogPositive : QI := ⟨((1416961006483 : Rat) / 1099511627776), ((1416961006485 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P02LogPositive_exact : logPos q11EdgeS001G008082P02LogArgument q11EdgeS001G008082P02LogK = q11EdgeS001G008082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P02LogArgument q11EdgeS001G008082P02LogK q11EdgeS001G008082P02LogDown q11EdgeS001G008082P02LogUp q11EdgeS001G008082P02LogY q11EdgeS001G008082P02LogH0 q11EdgeS001G008082P02LogP6 q11EdgeS001G008082P02LogPositive
    q11EdgeS001G008082P02LogDown_exact q11EdgeS001G008082P02LogUp_exact q11EdgeS001G008082P02LogY_exact q11EdgeS001G008082P02LogH0_exact q11EdgeS001G008082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02LogDown = N3.frac (62330871335) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G008082P02LogUp = N3.frac (997293941361) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082P02LogY = N3.frac (-6388605401) (131050348071) := rfl
  have hBridge7 : q11EdgeS001G008082P02LogH0 = N3.frac (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284) (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795) := rfl
  have hBridge8 : q11EdgeS001G008082P02LogP6 = N3.frac (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801) (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (62330871335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62330871334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (131050348071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131050348070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6388605401 : Int) * 1 < (0 : Int) * 131050348071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6388605400 rfl
  have hBridge16 : q11EdgeS001G008082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082P02LogY) = N3.frac (6388605401) (131050348071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6388605401) (131050348071))
  have hInt18 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6388605401 : Int) * (191895879463562930789524113921804569455400678878247211244763800158365924260641380447394147957767591935454728313284 : Int) * (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) = (-1225947051970563122345342948420579964089252405700636755171485946661021199065890454850318050018787157741610120693233782446884 : Int) * 131050348071 * 191743770205849845490065764049059975363459228945350611222624109626283219769939137906780998349226888415120946020795 := rfl
  have hBridge22 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0) = N3.frac (-1225947051970563122345342948420579964089252405700636755171485946661021199065890454850318050018787157741610120693233782446884) (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1225947051970563122345342948420579964089252405700636755171485946661021199065890454850318050018787157741610120693233782446884 : Int) * (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) = (-2451894103941126244690685896841159928178504811401273510342971893322042398131780909700636100037574315483220241386467564893768 : Int) * 1 * 25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) = N3.frac (-2451894103941126244690685896841159928178504811401273510342971893322042398131780909700636100037574315483220241386467564893768) (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3362763493831504189879175611699690873044192122474579552327760337200372242398294002003608055154180440410363742098906342209253845110213636898815111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6388605401 : Int) * (4622455847741880953399052287036485467999891792724179444840684788439084557607773689313616939491605336822713386747824801 : Int) * (3362763493831504189879175611699690873044192122474579552327760337200372242398294002003608055154180440410363742098906342209253845110213636898815111 : Int) = (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * 131050348071 * 25660088228149061654384864618889569717915076978678523515569643261038326818213201523970548685244784575146523359583167102149541646830241 := rfl
  have hBridge32 : ((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) = N3.frac (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201) (3362763493831504189879175611699690873044192122474579552327760337200372242398294002003608055154180440410363742098906342209253845110213636898815111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (131050348071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6388605401 : Int) * (-6388605401 : Int) * (17174193729530253421041 : Int) = (40814278969686370801 : Int) * 131050348071 * 131050348071 := rfl
  have hBridge37 : (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) = N3.frac (40814278969686370801) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082P02LogY ^ 2) = (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogY) := pow_two q11EdgeS001G008082P02LogY
  have hBridge39 : (q11EdgeS001G008082P02LogY ^ 2) = N3.frac (40814278969686370801) (17174193729530253421041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17174193729530253421041 - (40814278969686370801 : Int) * 1) * (17174193729530253421041 : Int) = (17133379450560567050240 : Int) * 1 * 17174193729530253421041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2)) = N3.frac (17133379450560567050240) (17174193729530253421041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3362763493831504189879175611699690873044192122474579552327760337200372242398294002003608055154180440410363742098906342209253845110213636898815111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17174193729530253421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3354771924066553702278203768044817294298212140097179479415524246867045194554745425629771048872015272471472710810251122277294287043339188478935040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17133379450560567050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * 17174193729530253421041 * (3354771924066553702278203768044817294298212140097179479415524246867045194554745425629771048872015272471472710810251122277294287043339188478935040 : Int) = (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * 3362763493831504189879175611699690873044192122474579552327760337200372242398294002003608055154180440410363742098906342209253845110213636898815111 * (17133379450560567050240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))) = N3.frac (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201) (3354771924066553702278203768044817294298212140097179479415524246867045194554745425629771048872015272471472710810251122277294287043339188478935040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3354771924066553702278203768044817294298212140097179479415524246867045194554745425629771048872015272471472710810251122277294287043339188478935040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * (1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 : Int) = (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * 1 * 3354771924066553702278203768044817294298212140097179479415524246867045194554745425629771048872015272471472710810251122277294287043339188478935040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2)))) = N3.frac (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201) (1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G008082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G008082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997293941361 : Int) * 68719476736 - (62330871335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G008082P02LogUp - q11EdgeS001G008082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997293941360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (62330871335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (997293941360 : Int) = (1 : Int) * 1099511627776 * (62330871335 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082P02LogUp - q11EdgeS001G008082P02LogDown) / q11EdgeS001G008082P02LogDown) = N3.frac (1) (997293941360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2451894103941126244690685896841159928178504811401273510342971893322042398131780909700636100037574315483220241386467564893768 : Int) * 1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 - (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * 25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445) * (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 : Int) = (-12602769616624654510686430731807558788988042158331733548275494780314593456723654252454842941509559412808848438286371416534650690508022439632636773 : Int) * 25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 * 1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) = N3.frac (-12602769616624654510686430731807558788988042158331733548275494780314593456723654252454842941509559412808848438286371416534650690508022439632636773) (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12602769616624654510686430731807558788988042158331733548275494780314593456723654252454842941509559412808848438286371416534650690508022439632636773 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040) * (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 : Int) = (15873835976474927169306691733537566247660509690591274134331817065310280346828332777012026234032953803653754989802052944429601075797162334310067408637025310237611 : Int) * 129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogK : Rat) * L2.lo)) = N3.frac (15873835976474927169306691733537566247660509690591274134331817065310280346828332777012026234032953803653754989802052944429601075797162334310067408637025310237611) (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2451894103941126244690685896841159928178504811401273510342971893322042398131780909700636100037574315483220241386467564893768 : Int) * 1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 + (29531046394767814312784214749242693344922121374413265304602380423960477964228718631134669162481160048986010922052155348670350201 : Int) * 25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445) * (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 : Int) = (-12602769616624649962905285937564154620218970774956958430268803120671736547957068962541236450286890218069797416187723872688968694476098744398705819 : Int) * 25128087825922461571834687951309868091736016687905475837857488436520877680877112565169320184835060140553877515587987154136445 * 1677385962033276851139101884022408647149106070048589739707762123433522597277372712814885524436007636235736355405125561138647143521669594239467520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) = N3.frac (-12602769616624649962905285937564154620218970774956958430268803120671736547957068962541236450286890218069797416187723872688968694476098744398705819) (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997293941360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25831743815312463507542169013945093166096233478748281991499536700876247998071539777349237076314517598030339873238933641535166010233711751287799808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12602769616624649962905285937564154620218970774956958430268803120671736547957068962541236450286890218069797416187723872688968694476098744398705819 : Int) * 997293941360 + (1 : Int) * 129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040) * (25831743815312463507542169013945093166096233478748281991499536700876247998071539777349237076314517598030339873238933641535166010233711751287799808 : Int) = (-2520553923299028156879452536276947706571176285275532457364193202343247442820960510509707244522422947878818861207655478396488106486223554704532511 : Int) * 129158719076562317537710845069725465830481167393741409957497683504381239990357698886746185381572587990151699366194668207675830051168558756438999040 * 997293941360 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogUp - q11EdgeS001G008082P02LogDown) / q11EdgeS001G008082P02LogDown)) = N3.frac (-2520553923299028156879452536276947706571176285275532457364193202343247442820960510509707244522422947878818861207655478396488106486223554704532511) (25831743815312463507542169013945093166096233478748281991499536700876247998071539777349237076314517598030339873238933641535166010233711751287799808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25831743815312463507542169013945093166096233478748281991499536700876247998071539777349237076314517598030339873238933641535166010233711751287799808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2520553923299028156879452536276947706571176285275532457364193202343247442820960510509707244522422947878818861207655478396488106486223554704532511 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25831743815312463507542169013945093166096233478748281991499536700876247998071539777349237076314517598030339873238933641535166010233711751287799808) * (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 : Int) = (15873835976487278560769731655162316851451516009836948476784389993108154708108187271766347255959658217181076471793939007102455838523878757585569220437251246890069 : Int) * 25831743815312463507542169013945093166096233478748281991499536700876247998071539777349237076314517598030339873238933641535166010233711751287799808 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogUp - q11EdgeS001G008082P02LogDown) / q11EdgeS001G008082P02LogDown)) + ((q11EdgeS001G008082P02LogK : Rat) * L2.hi)) = N3.frac (15873835976487278560769731655162316851451516009836948476784389993108154708108187271766347255959658217181076471793939007102455838523878757585569220437251246890069) (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416961006483 : Int) * 12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 ≤ (15873835976474927169306691733537566247660509690591274134331817065310280346828332777012026234032953803653754989802052944429601075797162334310067408637025310237611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1613264828462819505917145012282498010874541991237010331890845401401293082270147282371475831729121787513241443664723203140272672591950791549860401867067947483136 rfl
  have hInt115 : (15873835976474927169306691733537566247660509690591274134331817065310280346828332777012026234032953803653754989802052944429601075797162334310067408637025310237611 : Int) * 1099511627776 < ((1416961006483 : Int)+1) * 12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10704270483861925437483318575452245663449604984637071275689118616884576515198963100351968666482985679198918606364522956191605040722921831554139598132932052516863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogK : Rat) * L2.lo))) = N3.frac (1416961006483) 1099511627776 := root129_rdn_cert (1416961006483 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416961006485 : Int)-1) * 12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 < (15873835976487278560769731655162316851451516009836948476784389993108154708108187271766347255959658217181076471793939007102455838523878757585569220437251246890069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2876228048963688929417680448835948919464107732189848646701839466664545688554596927934588814145690834952396987393570578294621758476688964149484935185423918956543 rfl
  have hInt119 : (15873835976487278560769731655162316851451516009836948476784389993108154708108187271766347255959658217181076471793939007102455838523878757585569220437251246890069 : Int) * 1099511627776 ≤ (1416961006485 : Int) * 12317535312324744943400463587734743674324146975874081607579964018285869597469110382723444498212107466712160050029246159331877713314872623104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9441307263361056013982783138898794754860039243684232960878124551621323908914513454788855684066416631759763062635675581037255954838183658954515064814576081043456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogUp - q11EdgeS001G008082P02LogDown) / q11EdgeS001G008082P02LogDown)) + ((q11EdgeS001G008082P02LogK : Rat) * L2.hi))) = N3.frac (1416961006485) 1099511627776 := root129_rup_cert (1416961006485 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082P02LogPositive.lo = N3.frac (1416961006483) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082P02LogPositive.hi = N3.frac (1416961006485) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416961006483 : Int) * 1099511627776 = (1416961006483 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogK : Rat) * L2.lo))) = q11EdgeS001G008082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416961006485 : Int) * 1099511627776 = (1416961006485 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082P02LogY * q11EdgeS001G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P02LogY) * q11EdgeS001G008082P02LogP6) / ((1 : Rat) - (q11EdgeS001G008082P02LogY ^ 2))))) + ((q11EdgeS001G008082P02LogUp - q11EdgeS001G008082P02LogDown) / q11EdgeS001G008082P02LogDown)) + ((q11EdgeS001G008082P02LogK : Rat) * L2.hi))) = q11EdgeS001G008082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082P02LogValue : QI := ⟨((1416961006483 : Rat) / 1099511627776), ((1416961006485 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P02LogValue_exact : logI q11EdgeS001G008082P02LogArgument = q11EdgeS001G008082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P02LogArgument q11EdgeS001G008082P02LogK q11EdgeS001G008082P02LogPositive q11EdgeS001G008082P02LogValue q11EdgeS001G008082P02LogK_exact q11EdgeS001G008082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02LogArgument = N3.frac (5684674135146937248820316680157282838261401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (5684674135146937248820316680157282838261401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5684674135146937248820316680157282838261400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P02LogPositive.lo = N3.frac (1416961006483) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082P02LogPositive.hi = N3.frac (1416961006485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082P02LogValue.lo = N3.frac (1416961006483) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082P02LogValue.hi = N3.frac (1416961006485) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416961006483 : Int) * 1099511627776 = (1416961006483 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082P02LogPositive.lo = q11EdgeS001G008082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416961006485 : Int) * 1099511627776 = (1416961006485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082P02LogPositive.hi = q11EdgeS001G008082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P02AtanMagnitude : Rat := ((2381874304114392020549 : Rat) / 106531378225000000000)
def q11EdgeS001G008082P02AtanReduced : Rat := ((106531378225000000000 : Rat) / 2381874304114392020549)
def q11EdgeS001G008082P02AtanRatio : Rat := ((106531378225000000000 : Rat) / 2381874304114392020549)
def q11EdgeS001G008082P02AtanDown : Rat := ((49176603853 : Rat) / 1099511627776)
def q11EdgeS001G008082P02AtanUp : Rat := ((24588301927 : Rat) / 549755813888)
def q11EdgeS001G008082P02AtanIndex : Nat := 0
theorem q11EdgeS001G008082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P02AtanArgument = q11EdgeS001G008082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P02AtanArgument = N3.frac (2381874304114392020549) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (2381874304114392020549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381874304114392020549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P02AtanMagnitude = N3.frac (2381874304114392020549) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2381874304114392020549 : Int) * 106531378225000000000 = (2381874304114392020549 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082P02AtanArgument = q11EdgeS001G008082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P02AtanMagnitude = q11EdgeS001G008082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P02AtanMagnitude = N3.frac (2381874304114392020549) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (2381874304114392020549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2275342925889392020548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (2381874304114392020549 : Int) = (106531378225000000000 : Int) * 1 * (2381874304114392020549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P02AtanMagnitude) = N3.frac (106531378225000000000) (2381874304114392020549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P02AtanReduced = N3.frac (106531378225000000000) (2381874304114392020549) := rfl
  have hInt14 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 2381874304114392020549 = (106531378225000000000 : Int) * 2381874304114392020549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P02AtanMagnitude) = q11EdgeS001G008082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P02AtanIndex_exact : atIdx q11EdgeS001G008082P02AtanReduced = q11EdgeS001G008082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P02AtanReduced = N3.frac (106531378225000000000) (2381874304114392020549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2381874304114392020549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381874304114392020548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 2381874304114392020549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529623278314392020548 rfl
  have hBridge13 : q11EdgeS001G008082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P02AtanIndex]
theorem q11EdgeS001G008082P02AtanRatio_exact : (q11EdgeS001G008082P02AtanReduced - (q11EdgeS001G008082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P02AtanReduced * ((q11EdgeS001G008082P02AtanIndex : Rat) / 4)) = q11EdgeS001G008082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P02AtanReduced = N3.frac (106531378225000000000) (2381874304114392020549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 2381874304114392020549) * (2381874304114392020549 : Int) = (106531378225000000000 : Int) * 2381874304114392020549 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P02AtanReduced - ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (2381874304114392020549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2381874304114392020549 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P02AtanReduced * ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P02AtanReduced * ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (2381874304114392020549 : Int) = (106531378225000000000 : Int) * 2381874304114392020549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P02AtanReduced - ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P02AtanReduced * ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (2381874304114392020549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P02AtanRatio = N3.frac (106531378225000000000) (2381874304114392020549) := rfl
  have hInt35 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2381874304114392020549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 2381874304114392020549 = (106531378225000000000 : Int) * 2381874304114392020549 := rfl
  have hBridge38 : ((q11EdgeS001G008082P02AtanReduced - ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P02AtanReduced * ((q11EdgeS001G008082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P02AtanDown_exact : rdn q11EdgeS001G008082P02AtanRatio = q11EdgeS001G008082P02AtanDown := by
  have hBridge1 : q11EdgeS001G008082P02AtanRatio = N3.frac (106531378225000000000) (2381874304114392020549) := rfl
  have hInt2 : 0 < (2381874304114392020549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49176603853 : Int) * 2381874304114392020549 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316967187117591424703 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((49176603853 : Int)+1) * 2381874304114392020549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064907116996800595845 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P02AtanRatio) = N3.frac (49176603853) 1099511627776 := root129_rdn_cert (49176603853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49176603853 : Int) * 1099511627776 = (49176603853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P02AtanRatio) = q11EdgeS001G008082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P02AtanUp_exact : rup q11EdgeS001G008082P02AtanRatio = q11EdgeS001G008082P02AtanUp := by
  have hBridge1 : q11EdgeS001G008082P02AtanRatio = N3.frac (106531378225000000000) (2381874304114392020549) := rfl
  have hInt2 : 0 < (2381874304114392020549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49176603854 : Int)-1) * 2381874304114392020549 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316967187117591424702 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (49176603854 : Int) * 2381874304114392020549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2064907116996800595846 rfl
  have hBridge5 : (rup q11EdgeS001G008082P02AtanRatio) = N3.frac (49176603854) 1099511627776 := root129_rup_cert (49176603854 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P02AtanUp = N3.frac (24588301927) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49176603854 : Int) * 549755813888 = (24588301927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P02AtanRatio) = q11EdgeS001G008082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P02AtanH0 : Rat := ((8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G008082P02AtanH1 : Rat := ((2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G008082P02AtanH2 : Rat := ((1222678202762620079649498906005339244864209057836063950611799888252091899613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082P02AtanH3 : Rat := ((144463913982196023037780031283783958120235157398959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082P02AtanH4 : Rat := ((13276418970462286871757455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P02AtanP1 : Rat := ((2418338366514894445609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082P02AtanP2 : Rat := ((5848360454957927940778206159906999459380881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082P02AtanP3 : Rat := ((14143314469433260369224473175646993229296866418817027436869001529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082P02AtanP4 : Rat := ((34203320011115701890175455721042166360000697522888828436252671861409368403031828336161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082P02AtanP5 : Rat := ((82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082P02AtanP6 : Rat := ((200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082P02AtanH6_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 6 0 = q11EdgeS001G008082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P02AtanH5_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 5 1 = q11EdgeS001G008082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2418338366514894445609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH6)) = q11EdgeS001G008082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P02AtanDown ^ 2) 5 0 q11EdgeS001G008082P02AtanH6 q11EdgeS001G008082P02AtanH5 q11EdgeS001G008082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f7401e371420723 : q11EdgeS001G008082P02AtanH4 = N3.frac (13276418970462286871757455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanH4_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 4 2 = q11EdgeS001G008082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH4 = N3.frac (13276418970462286871757455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f7401e371420723
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2418338366514894445609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2418338366514894445609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH5) = N3.frac (-2418338366514894445609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2418338366514894445609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276418970462286871757455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH5)) = N3.frac (13276418970462286871757455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276418970462286871757455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276418970462286871757455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH5)) = q11EdgeS001G008082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P02AtanDown ^ 2) 4 1 q11EdgeS001G008082P02AtanH5 q11EdgeS001G008082P02AtanH4 q11EdgeS001G008082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2e8de1d23ad38b5 : q11EdgeS001G008082P02AtanH3 = N3.frac (144463913982196023037780031283783958120235157398959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanH3_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 3 3 = q11EdgeS001G008082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH3 = N3.frac (144463913982196023037780031283783958120235157398959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2e8de1d23ad38b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P02AtanH4 = N3.frac (13276418970462286871757455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f7401e371420723
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2418338366514894445609 : Int) * (13276418970462286871757455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32106873366195123483538165018294403671737765095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH4) = N3.frac (-32106873366195123483538165018294403671737765095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32106873366195123483538165018294403671737765095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144463913982196023037780031283783958120235157398959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH4)) = N3.frac (144463913982196023037780031283783958120235157398959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144463913982196023037780031283783958120235157398959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144463913982196023037780031283783958120235157398959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH4)) = q11EdgeS001G008082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P02AtanDown ^ 2) 3 2 q11EdgeS001G008082P02AtanH4 q11EdgeS001G008082P02AtanH3 q11EdgeS001G008082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08741f9032428deb : q11EdgeS001G008082P02AtanH2 = N3.frac (1222678202762620079649498906005339244864209057836063950611799888252091899613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanH2_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 2 4 = q11EdgeS001G008082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH2 = N3.frac (1222678202762620079649498906005339244864209057836063950611799888252091899613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08741f9032428deb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P02AtanH3 = N3.frac (144463913982196023037780031283783958120235157398959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2e8de1d23ad38b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2418338366514894445609 : Int) * (144463913982196023037780031283783958120235157398959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-349362625760052150345252401900657320847456539747997473294641848738721031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH3) = N3.frac (-349362625760052150345252401900657320847456539747997473294641848738721031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-349362625760052150345252401900657320847456539747997473294641848738721031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222678202762620079649498906005339244864209057836063950611799888252091899613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH3)) = N3.frac (1222678202762620079649498906005339244864209057836063950611799888252091899613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222678202762620079649498906005339244864209057836063950611799888252091899613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222678202762620079649498906005339244864209057836063950611799888252091899613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH3)) = q11EdgeS001G008082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P02AtanDown ^ 2) 2 3 q11EdgeS001G008082P02AtanH3 q11EdgeS001G008082P02AtanH2 q11EdgeS001G008082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d55450588d64d6b8 : q11EdgeS001G008082P02AtanH1 = N3.frac (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanH1_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 1 5 = q11EdgeS001G008082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH1 = N3.frac (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d55450588d64d6b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P02AtanH2 = N3.frac (1222678202762620079649498906005339244864209057836063950611799888252091899613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08741f9032428deb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2418338366514894445609 : Int) * (1222678202762620079649498906005339244864209057836063950611799888252091899613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2956849607642321544668026795207159858942856376087994013514821207131479580427147463043755316649317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH2) = N3.frac (-2956849607642321544668026795207159858942856376087994013514821207131479580427147463043755316649317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2956849607642321544668026795207159858942856376087994013514821207131479580427147463043755316649317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH2)) = N3.frac (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH2)) = q11EdgeS001G008082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P02AtanDown ^ 2) 1 4 q11EdgeS001G008082P02AtanH2 q11EdgeS001G008082P02AtanH1 q11EdgeS001G008082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3bca40d82dd86b3 : q11EdgeS001G008082P02AtanH0 = N3.frac (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanH0_exact : hsum (-q11EdgeS001G008082P02AtanDown ^ 2) 0 6 = q11EdgeS001G008082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge8 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (-2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P02AtanH0 = N3.frac (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3bca40d82dd86b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P02AtanH1 = N3.frac (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d55450588d64d6b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2418338366514894445609 : Int) * (2464108176881008823621582043830625532507180866945845955275318235827532303696212687813477455095095963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5959047343394413468604349671211567081106974733292245818265795528728157121130379918685513234977185010414226086243538976467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH1) = N3.frac (-5959047343394413468604349671211567081106974733292245818265795528728157121130379918685513234977185010414226086243538976467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5959047343394413468604349671211567081106974733292245818265795528728157121130379918685513234977185010414226086243538976467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH1)) = N3.frac (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P02AtanDown ^ 2)) * q11EdgeS001G008082P02AtanH1)) = q11EdgeS001G008082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P02AtanDown ^ 2) 0 5 q11EdgeS001G008082P02AtanH1 q11EdgeS001G008082P02AtanH0 q11EdgeS001G008082P02AtanH1_exact hBridge33
theorem q11EdgeS001G008082P02AtanP0_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf0058ce1a825c26 : q11EdgeS001G008082P02AtanP1 = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanP1_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP1 = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf0058ce1a825c26
  have hBridge2 : q11EdgeS001G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge10 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2418338366514894445609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02AtanP0 * (q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2418338366514894445609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2418338366514894445609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P02AtanP0 * (q11EdgeS001G008082P02AtanDown ^ 2)) = q11EdgeS001G008082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02AtanDown ^ 2) 0 q11EdgeS001G008082P02AtanP0 q11EdgeS001G008082P02AtanP1 q11EdgeS001G008082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84187e52fed3e6b3 : q11EdgeS001G008082P02AtanP2 = N3.frac (5848360454957927940778206159906999459380881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanP2_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP2 = N3.frac (5848360454957927940778206159906999459380881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84187e52fed3e6b3
  have hBridge2 : q11EdgeS001G008082P02AtanP1 = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf0058ce1a825c26
  have hBridge3 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge10 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2418338366514894445609 : Int) * (2418338366514894445609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5848360454957927940778206159906999459380881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02AtanP1 * (q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (5848360454957927940778206159906999459380881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5848360454957927940778206159906999459380881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5848360454957927940778206159906999459380881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P02AtanP1 * (q11EdgeS001G008082P02AtanDown ^ 2)) = q11EdgeS001G008082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02AtanDown ^ 2) 1 q11EdgeS001G008082P02AtanP1 q11EdgeS001G008082P02AtanP2 q11EdgeS001G008082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d024cf18010bffb : q11EdgeS001G008082P02AtanP3 = N3.frac (14143314469433260369224473175646993229296866418817027436869001529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanP3_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP3 = N3.frac (14143314469433260369224473175646993229296866418817027436869001529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d024cf18010bffb
  have hBridge2 : q11EdgeS001G008082P02AtanP2 = N3.frac (5848360454957927940778206159906999459380881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84187e52fed3e6b3
  have hBridge3 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge10 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5848360454957927940778206159906999459380881 : Int) * (2418338366514894445609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14143314469433260369224473175646993229296866418817027436869001529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02AtanP2 * (q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (14143314469433260369224473175646993229296866418817027436869001529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14143314469433260369224473175646993229296866418817027436869001529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14143314469433260369224473175646993229296866418817027436869001529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P02AtanP2 * (q11EdgeS001G008082P02AtanDown ^ 2)) = q11EdgeS001G008082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02AtanDown ^ 2) 2 q11EdgeS001G008082P02AtanP2 q11EdgeS001G008082P02AtanP3 q11EdgeS001G008082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26a4447dd685efae : q11EdgeS001G008082P02AtanP4 = N3.frac (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanP4_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP4 = N3.frac (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26a4447dd685efae
  have hBridge2 : q11EdgeS001G008082P02AtanP3 = N3.frac (14143314469433260369224473175646993229296866418817027436869001529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d024cf18010bffb
  have hBridge3 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge10 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14143314469433260369224473175646993229296866418817027436869001529 : Int) * (2418338366514894445609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02AtanP3 * (q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P02AtanP3 * (q11EdgeS001G008082P02AtanDown ^ 2)) = q11EdgeS001G008082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02AtanDown ^ 2) 3 q11EdgeS001G008082P02AtanP3 q11EdgeS001G008082P02AtanP4 q11EdgeS001G008082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7320439d5f971a00 : q11EdgeS001G008082P02AtanP5 = N3.frac (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanP5_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP5 = N3.frac (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7320439d5f971a00
  have hBridge2 : q11EdgeS001G008082P02AtanP4 = N3.frac (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26a4447dd685efae
  have hBridge3 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge10 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34203320011115701890175455721042166360000697522888828436252671861409368403031828336161 : Int) * (2418338366514894445609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02AtanP4 * (q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P02AtanP4 * (q11EdgeS001G008082P02AtanDown ^ 2)) = q11EdgeS001G008082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02AtanDown ^ 2) 4 q11EdgeS001G008082P02AtanP4 q11EdgeS001G008082P02AtanP5 q11EdgeS001G008082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07f6593830c88b1b : q11EdgeS001G008082P02AtanP6 = N3.frac (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanP6_exact : (q11EdgeS001G008082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P02AtanP6 = N3.frac (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_07f6593830c88b1b
  have hBridge2 : q11EdgeS001G008082P02AtanP5 = N3.frac (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7320439d5f971a00
  have hBridge3 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49176603853 : Int) * (49176603853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2418338366514894445609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P02AtanDown ^ 2) = (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanDown) := pow_two q11EdgeS001G008082P02AtanDown
  have hBridge10 : (q11EdgeS001G008082P02AtanDown ^ 2) = N3.frac (2418338366514894445609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82715201045067747841140658084027269089369188210008125624082764538278744316405392009742006378855274982367049 : Int) * (2418338366514894445609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P02AtanP5 * (q11EdgeS001G008082P02AtanDown ^ 2)) = N3.frac (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P02AtanP5 * (q11EdgeS001G008082P02AtanDown ^ 2)) = q11EdgeS001G008082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P02AtanDown ^ 2) 5 q11EdgeS001G008082P02AtanP5 q11EdgeS001G008082P02AtanP6 q11EdgeS001G008082P02AtanP5_exact hBridge19
def q11EdgeS001G008082P02AtanSeries : QI := ⟨((531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Rat) / (3465 * 2 ^ 520)), ((531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G008082P02AtanShifted : QI := ⟨((531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Rat) / (3465 * 2 ^ 520)), ((531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G008082P02AtanPositive : QI := ⟨((346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139 : Rat) / (66089630126953125 * 2 ^ 520)), ((346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G008082P02AtanValue : QI := ⟨((838982487013 : Rat) / 549755813888), ((419491243507 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1ec86269ce2a6b3b : q11EdgeS001G008082P02AtanSeries.lo = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d5b948521fdbdc7 : q11EdgeS001G008082P02AtanSeries.hi = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanSeries_exact : atser q11EdgeS001G008082P02AtanRatio = q11EdgeS001G008082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P02AtanRatio q11EdgeS001G008082P02AtanDown q11EdgeS001G008082P02AtanUp q11EdgeS001G008082P02AtanH0 q11EdgeS001G008082P02AtanP6 q11EdgeS001G008082P02AtanSeries
    q11EdgeS001G008082P02AtanDown_exact q11EdgeS001G008082P02AtanUp_exact q11EdgeS001G008082P02AtanH0_exact q11EdgeS001G008082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02AtanDown = N3.frac (49176603853) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P02AtanUp = N3.frac (24588301927) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P02AtanH0 = N3.frac (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3bca40d82dd86b3
  have hBridge7 : q11EdgeS001G008082P02AtanP6 = N3.frac (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_07f6593830c88b1b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49176603853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49176603853 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (49176603853 : Int) * (8941536780227743849689155581319224577471323597419967226139968874884615853167224359473035635880700400914990264799326525571373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (439714412078288882416120781212619434179448589017892581152128515689950874895288207689377141301057156383974754981388051089218284498300169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanH0) = N3.frac (439714412078288882416120781212619434179448589017892581152128515689950874895288207689377141301057156383974754981388051089218284498300169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49176603853 : Int) * (200033344181280227258981262095601522375392035442346525807385555950861085168736721620333153790356871352898236522993062945404337841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9836960524193620354296733562425360679598369682519610720380640466629662319576659419577063773830505274017960740913525982333242488914634301373 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) = N3.frac (9836960524193620354296733562425360679598369682519610720380640466629662319576659419577063773830505274017960740913525982333242488914634301373) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9836960524193620354296733562425360679598369682519610720380640466629662319576659419577063773830505274017960740913525982333242488914634301373 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (756689271091816950330517966340412359969105360193816209260049266663820178428973801505927982602346559539843133916425075564095576070356484721 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) / (13 : Rat)) = N3.frac (756689271091816950330517966340412359969105360193816209260049266663820178428973801505927982602346559539843133916425075564095576070356484721) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((439714412078288882416120781212619434179448589017892581152128515689950874895288207689377141301057156383974754981388051089218284498300169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (756689271091816950330517966340412359969105360193816209260049266663820178428973801505927982602346559539843133916425075564095576070356484721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanH0) - ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) / (13 : Rat))) = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((439714412078288882416120781212619434179448589017892581152128515689950874895288207689377141301057156383974754981388051089218284498300169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (756689271091816950330517966340412359969105360193816209260049266663820178428973801505927982602346559539843133916425075564095576070356484721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (531582106018110188117521922360132665365984741816043617210950077667861405916669597745394353017770836850951856348816277183076195465468145618621630634187245702009 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanH0) + ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) / (13 : Rat))) = N3.frac (531582106018110188117521922360132665365984741816043617210950077667861405916669597745394353017770836850951856348816277183076195465468145618621630634187245702009) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24588301927 : Int) * 1099511627776 - (49176603853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082P02AtanUp - q11EdgeS001G008082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((531582106018110188117521922360132665365984741816043617210950077667861405916669597745394353017770836850951856348816277183076195465468145618621630634187245702009 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanH0) + ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P02AtanUp - q11EdgeS001G008082P02AtanDown)) = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P02AtanSeries.lo = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ec86269ce2a6b3b
  have hBridge52 : q11EdgeS001G008082P02AtanSeries.hi = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d5b948521fdbdc7
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanH0) - ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) / (13 : Rat))) = q11EdgeS001G008082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanH0) + ((q11EdgeS001G008082P02AtanDown * q11EdgeS001G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P02AtanUp - q11EdgeS001G008082P02AtanDown)) = q11EdgeS001G008082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ca0d980e0b380504 : q11EdgeS001G008082P02AtanShifted.lo = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ac825c8dd75bc84 : q11EdgeS001G008082P02AtanShifted.hi = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanShifted_exact : atanS q11EdgeS001G008082P02AtanReduced = q11EdgeS001G008082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P02AtanReduced q11EdgeS001G008082P02AtanRatio q11EdgeS001G008082P02AtanIndex q11EdgeS001G008082P02AtanSeries q11EdgeS001G008082P02AtanShifted
    q11EdgeS001G008082P02AtanIndex_exact q11EdgeS001G008082P02AtanRatio_exact q11EdgeS001G008082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02AtanSeries.lo = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ec86269ce2a6b3b
  have hBridge5 : q11EdgeS001G008082P02AtanSeries.hi = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d5b948521fdbdc7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P02AtanSeries.lo) = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P02AtanSeries.hi) = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P02AtanShifted.lo = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca0d980e0b380504
  have hBridge17 : q11EdgeS001G008082P02AtanShifted.hi = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ac825c8dd75bc84
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P02AtanSeries.lo) = q11EdgeS001G008082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P02AtanSeries.hi) = q11EdgeS001G008082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_154b9036d79e8206 : q11EdgeS001G008082P02AtanPositive.lo = N3.frac (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19183a7a4c203524 : q11EdgeS001G008082P02AtanPositive.hi = N3.frac (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P02AtanPositive_exact : atanP q11EdgeS001G008082P02AtanMagnitude = q11EdgeS001G008082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P02AtanMagnitude q11EdgeS001G008082P02AtanReduced q11EdgeS001G008082P02AtanShifted q11EdgeS001G008082P02AtanPositive
    q11EdgeS001G008082P02AtanReduced_exact q11EdgeS001G008082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02AtanMagnitude = N3.frac (2381874304114392020549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (2381874304114392020549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2275342925889392020548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P02AtanShifted.lo = N3.frac (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca0d980e0b380504
  have hBridge24 : q11EdgeS001G008082P02AtanShifted.hi = N3.frac (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ac825c8dd75bc84
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (531582106028927046844366835441869899767218063065462509775284202705588384781771510820404840891487697498066856028885077499411869413800872854350364542773541161849 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P02AtanShifted.hi) = N3.frac (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (531582106018110182873665273693841199575495235076985962625049931524715075744528179765120516504982392414870936914554619571963277424642371959439288466616806585479 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P02AtanShifted.lo) = N3.frac (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P02AtanPositive.lo = N3.frac (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_154b9036d79e8206
  have hBridge46 : q11EdgeS001G008082P02AtanPositive.hi = N3.frac (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19183a7a4c203524
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P02AtanShifted.hi) = q11EdgeS001G008082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P02AtanShifted.lo) = q11EdgeS001G008082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P02AtanValue_exact : atanI q11EdgeS001G008082P02AtanArgument = q11EdgeS001G008082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P02AtanArgument q11EdgeS001G008082P02AtanMagnitude q11EdgeS001G008082P02AtanPositive q11EdgeS001G008082P02AtanValue
    q11EdgeS001G008082P02AtanMagnitude_exact q11EdgeS001G008082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02AtanArgument = N3.frac (2381874304114392020549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (2381874304114392020549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381874304114392020549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P02AtanPositive.lo = N3.frac (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_154b9036d79e8206
  have hBridge10 : q11EdgeS001G008082P02AtanPositive.hi = N3.frac (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19183a7a4c203524
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1677964974026 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22295264604131268676418603741174457439105010249740724995080683964866577714888796314477195897618892306369850502613175935358983982719319499930901239713770412316365288441380864 rfl
  have hInt13 : (346189691021619780143527378168225760572519353137623457683502634157852778872711104701397166575746141180258629529805905350539355345388014968915261061751182851935095320379620139 : Int) * 1099511627776 < ((1677964974026 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204550704523071362915495442248978163809508283541043664916111407844195494375955150338933421500566265784186596707426736985579771895910538238664765722229986387683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P02AtanPositive.lo) = N3.frac (1677964974026) 1099511627776 := root129_rdn_cert (1677964974026 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1677964974028 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22295375822874757161897441710822232137941565829717399032288100792063212444562541581286751810216694028375433929178035314509504919888323264560736454598156420452188709084725247 rfl
  have hInt17 : (346189691021826095451719972152427384619755863293501889306862900928565911581186653841764275725920997378277802045704806489034598823907210598562661828070539388865111313880745173 : Int) * 1099511627776 ≤ (1677964974028 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204550593304327874430016604279330389110671727961066990878903991016998859646281405072123865587968464062181013280861877606429250958741534474034930507345600379547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G008082P02AtanPositive.hi) = N3.frac (1677964974028) 1099511627776 := root129_rup_cert (1677964974028 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P02AtanValue.lo = N3.frac (838982487013) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G008082P02AtanValue.hi = N3.frac (419491243507) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677964974026 : Int) * 549755813888 = (838982487013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P02AtanPositive.lo) = q11EdgeS001G008082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677964974028 : Int) * 274877906944 = (419491243507 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P02AtanPositive.hi) = q11EdgeS001G008082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P02 : EV := ⟨⟨((-37579503987 : Rat) / 68719476736), ((-601272063789 : Rat) / 1099511627776)⟩, ⟨((1416961006483 : Rat) / 2199023255552), ((1416961006485 : Rat) / 2199023255552)⟩, ⟨((838982487013 : Rat) / 549755813888), ((419491243507 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G008082P02AtU_exact : edge q11EdgeS001G008082P02U q11EdgeS001G008082Y = q11EdgeS001G008082P02 := by
  refine q11Edge082_exact q11EdgeS001G008082P02U q11EdgeS001G008082Y q11EdgeS001G008082P02LogArgument q11EdgeS001G008082P02AtanArgument q11EdgeS001G008082P02LogValue q11EdgeS001G008082P02AtanValue q11EdgeS001G008082P02
    q11EdgeS001G008082P02LogArgument_exact q11EdgeS001G008082P02AtanArgument_exact q11EdgeS001G008082P02LogValue_exact q11EdgeS001G008082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P02U = N3.frac (2381874304114392020549) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (2381874304114392020549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381874304114392020549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P02LogValue.lo = N3.frac (1416961006483) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082P02LogValue.hi = N3.frac (1416961006485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416961006483 : Int) * (2199023255552 : Int) = (1416961006483 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) = N3.frac (1416961006483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416961006485 : Int) * (2199023255552 : Int) = (1416961006485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) = N3.frac (1416961006485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P02AtanValue.lo = N3.frac (838982487013) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G008082P02AtanValue.hi = N3.frac (419491243507) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416961006483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782062249069 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782062249069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2381874304114392020549 : Int) * (-782062249069 : Int) * (2752586254046476700638521589760000 : Int) = (-1862773975275360703842098204118881 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1862773975275360703842098204118881) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (838982487013 : Int) * (2150458010973809922373844992 : Int) = (279306127025415792162265625 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.lo) = N3.frac (279306127025415792162265625) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1862773975275360703842098204118881 : Int) * 2150458010973809922373844992 + (279306127025415792162265625 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-1505262132682828489874398204118881 : Int) * 2752586254046476700638521589760000 * 2150458010973809922373844992 := rfl
  have hBridge57 : ((q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.lo)) = N3.frac (-1505262132682828489874398204118881) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416961006485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782062249067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782062249067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2381874304114392020549 : Int) * (-782062249067 : Int) * (2752586254046476700638521589760000 : Int) = (-1862773975270596955233869420077783 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1862773975270596955233869420077783) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075229005486904961186922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (419491243507 : Int) * (1075229005486904961186922496 : Int) = (139653063512874351359609375 : Int) * 250346261422826201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.hi) = N3.frac (139653063512874351359609375) (1075229005486904961186922496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075229005486904961186922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1862773975270596955233869420077783 : Int) * 1075229005486904961186922496 + (139653063512874351359609375 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-1505262132677638615753269420077783 : Int) * 2752586254046476700638521589760000 * 1075229005486904961186922496 := rfl
  have hBridge77 : ((q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.hi)) = N3.frac (-1505262132677638615753269420077783) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-601272063792 : Int) * 2752586254046476700638521589760000 ≤ (-1505262132682828489874398204118881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345414053539337251582017844281344 rfl
  have hInt80 : (-1505262132682828489874398204118881 : Int) * 1099511627776 < ((-601272063792 : Int)+1) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2407172200507139449056503745478655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.lo))) = N3.frac (-601272063792) 1099511627776 := root129_rdn_cert (-601272063792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-601272063789 : Int)-1) * 2752586254046476700638521589760000 < (-1505262132677638615753269420077783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546568488321230585860207927099391 rfl
  have hInt84 : (-1505262132677638615753269420077783 : Int) * 1099511627776 ≤ (-601272063789 : Int) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206017765725246114778313662660608 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.hi))) = N3.frac (-601272063789) 1099511627776 := root129_rup_cert (-601272063789 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P02.g.lo = N3.frac (-37579503987) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-601272063792 : Int) * 68719476736 = (-37579503987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.lo))) = q11EdgeS001G008082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P02.g.hi = N3.frac (-601272063789) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-601272063789 : Int) * 1099511627776 = (-601272063789 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P02AtanValue.hi))) = q11EdgeS001G008082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P02.l.lo = N3.frac (1416961006483) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416961006483 : Int) * 2199023255552 = (1416961006483 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.lo) = q11EdgeS001G008082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P02.l.hi = N3.frac (1416961006485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416961006485 : Int) * 2199023255552 = (1416961006485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P02LogValue.hi) = q11EdgeS001G008082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P02.a.lo = N3.frac (838982487013) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838982487013 : Int) * 549755813888 = (838982487013 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G008082P02AtanValue.lo = q11EdgeS001G008082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P02.a.hi = N3.frac (419491243507) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419491243507 : Int) * 274877906944 = (419491243507 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G008082P02AtanValue.hi = q11EdgeS001G008082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P02_exact : edge (q11EdgeS001G008082X - pinnedEdge 2) q11EdgeS001G008082Y = q11EdgeS001G008082P02 := by
  rw [q11EdgeS001G008082P02U_exact]
  exact q11EdgeS001G008082P02AtU_exact

end Li2Lean.P0.Q11Data
end
