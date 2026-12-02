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
def q11EdgeS001G008082E0U : Rat := ((3007739957671457523049 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082E0LogArgument : Rat := ((9057848587520019096606931743045098366256401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082E0AtanArgument : Rat := ((3007739957671457523049 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082E0U_exact : q11EdgeS001G008082X = q11EdgeS001G008082E0U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082E0U = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007739957671457523049 : Int) * 1251731307114131005000 = (3007739957671457523049 : Int) * 1251731307114131005000 := rfl
  have hBridge6 : q11EdgeS001G008082X = q11EdgeS001G008082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G008082E0LogArgument_exact : q11EdgeS001G008082E0U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082E0LogArgument := by
  have hBridge1 : q11EdgeS001G008082E0U = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007739957671457523049 : Int) * (3007739957671457523049 : Int) * (1566831265209650953128772956302310025000000 : Int) = (9046499652973501092456306743045098366256401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082E0U * q11EdgeS001G008082E0U) = N3.frac (9046499652973501092456306743045098366256401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0U ^ 2) = (q11EdgeS001G008082E0U * q11EdgeS001G008082E0U) := pow_two q11EdgeS001G008082E0U
  have hBridge8 : (q11EdgeS001G008082E0U ^ 2) = N3.frac (9046499652973501092456306743045098366256401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9046499652973501092456306743045098366256401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (9057848587520019096606931743045098366256401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082E0U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (9057848587520019096606931743045098366256401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082E0LogArgument = N3.frac (9057848587520019096606931743045098366256401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9057848587520019096606931743045098366256401 : Int) * 1566831265209650953128772956302310025000000 = (9057848587520019096606931743045098366256401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082E0U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082E0AtanArgument_exact : q11EdgeS001G008082E0U / q11EdgeS001G008082Y = q11EdgeS001G008082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G008082E0U = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007739957671457523049 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (3007739957671457523049 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082E0U / q11EdgeS001G008082Y) = N3.frac (3007739957671457523049) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082E0AtanArgument = N3.frac (3007739957671457523049) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007739957671457523049 : Int) * 106531378225000000000 = (3007739957671457523049 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082E0U / q11EdgeS001G008082Y) = q11EdgeS001G008082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082E0LogK : Int := 3
def q11EdgeS001G008082E0LogDown : Rat := ((397267165335 : Rat) / 549755813888)
def q11EdgeS001G008082E0LogUp : Rat := ((794534330671 : Rat) / 1099511627776)
def q11EdgeS001G008082E0LogY : Rat := ((-152488648553 : Rat) / 947022979223)
theorem q11EdgeS001G008082E0LogK_exact : logRed q11EdgeS001G008082E0LogArgument = q11EdgeS001G008082E0LogK := by
  have hBridge1 : q11EdgeS001G008082E0LogArgument = N3.frac (9057848587520019096606931743045098366256401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-423704339110003379390165245666955219296399 : Int) * 9057848587520019096606931743045098366256401 + (2449433984852300688342826084779304457953074 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082E0LogArgument.num = (9057848587520019096606931743045098366256401 : Int) ∧ q11EdgeS001G008082E0LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (-423704339110003379390165245666955219296399) (2449433984852300688342826084779304457953074) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9057848587520019096606931743045098366256401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9057848587520019096606931743045098366256401 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9057848587520019096606931743045098366256401 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9057848587520019096606931743045098366256401 : Int) * 1 * (6267325060838603812515091825209240100000000 : Int) = (9057848587520019096606931743045098366256401 : Int) * 1566831265209650953128772956302310025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082E0LogArgument / pow2z (2 : Int)) = N3.frac (9057848587520019096606931743045098366256401) (6267325060838603812515091825209240100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6267325060838603812515091825209240100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6267325060838603812515091825209240099999999 rfl
  have hInt41 : (4 : Int) * 6267325060838603812515091825209240100000000 < (9057848587520019096606931743045098366256401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104245519205642039760427928298334698769202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G008082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9057848587520019096606931743045098366256401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G008082E0LogDown_exact : rdn (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK) = q11EdgeS001G008082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogArgument = N3.frac (9057848587520019096606931743045098366256401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12534650121677207625030183650418480200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9057848587520019096606931743045098366256401 : Int) * 1 * (12534650121677207625030183650418480200000000 : Int) = (9057848587520019096606931743045098366256401 : Int) * 1566831265209650953128772956302310025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK) = N3.frac (9057848587520019096606931743045098366256401) (12534650121677207625030183650418480200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12534650121677207625030183650418480200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794534330670 : Int) * 12534650121677207625030183650418480200000000 ≤ (9057848587520019096606931743045098366256401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3244377748915214008016640554965960889394176 rfl
  have hInt18 : (9057848587520019096606931743045098366256401 : Int) * 1099511627776 < ((794534330670 : Int)+1) * 12534650121677207625030183650418480200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9290272372761993617013543095452519310605823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK)) = N3.frac (794534330670) 1099511627776 := root129_rdn_cert (794534330670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082E0LogDown = N3.frac (397267165335) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794534330670 : Int) * 549755813888 = (397267165335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK)) = q11EdgeS001G008082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082E0LogUp_exact : rup (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK) = q11EdgeS001G008082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogArgument = N3.frac (9057848587520019096606931743045098366256401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12534650121677207625030183650418480200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9057848587520019096606931743045098366256401 : Int) * 1 * (12534650121677207625030183650418480200000000 : Int) = (9057848587520019096606931743045098366256401 : Int) * 1566831265209650953128772956302310025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK) = N3.frac (9057848587520019096606931743045098366256401) (12534650121677207625030183650418480200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12534650121677207625030183650418480200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794534330671 : Int)-1) * 12534650121677207625030183650418480200000000 < (9057848587520019096606931743045098366256401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3244377748915214008016640554965960889394175 rfl
  have hInt18 : (9057848587520019096606931743045098366256401 : Int) * 1099511627776 ≤ (794534330671 : Int) * 12534650121677207625030183650418480200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9290272372761993617013543095452519310605824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK)) = N3.frac (794534330671) 1099511627776 := root129_rup_cert (794534330671 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082E0LogUp = N3.frac (794534330671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794534330671 : Int) * 1099511627776 = (794534330671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082E0LogArgument / pow2z q11EdgeS001G008082E0LogK)) = q11EdgeS001G008082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082E0LogY_exact : logCoordinate q11EdgeS001G008082E0LogDown = q11EdgeS001G008082E0LogY := by
  have hBridge1 : q11EdgeS001G008082E0LogDown = N3.frac (397267165335) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397267165335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152488648553 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082E0LogDown - (1 : Rat)) = N3.frac (-152488648553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397267165335 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947022979223 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082E0LogDown + (1 : Rat)) = N3.frac (947022979223) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152488648553 : Int) * 549755813888 * (947022979223 : Int) = (-152488648553 : Int) * 549755813888 * (947022979223 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082E0LogDown - (1 : Rat)) / (q11EdgeS001G008082E0LogDown + (1 : Rat))) = N3.frac (-152488648553) (947022979223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082E0LogDown = ((q11EdgeS001G008082E0LogDown - (1 : Rat)) / (q11EdgeS001G008082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082E0LogDown = N3.frac (-152488648553) (947022979223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt23 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152488648553 : Int) * 947022979223 = (-152488648553 : Int) * 947022979223 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082E0LogDown = q11EdgeS001G008082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082E0LogH0 : Rat := ((2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172 : Rat) / 2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785)
def q11EdgeS001G008082E0LogH1 : Rat := ((759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443 : Rat) / 2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665)
def q11EdgeS001G008082E0LogH2 : Rat := ((509363959341252095345150566737542836020750586198016327192180190050163272032 : Rat) / 2499575975770798444948224727138675388744167299277100845489876327219602179385)
def q11EdgeS001G008082E0LogH3 : Rat := ((81269946747727592114583055617512811911440423492559 : Rat) / 557410702691225759236231258892261883498674810390613)
def q11EdgeS001G008082E0LogH4 : Rat := ((10074652846378156727465300 : Rat) / 88788399794464262278689171)
def q11EdgeS001G008082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082E0LogP1 : Rat := ((23252787937520348993809 : Rat) / 896852523176406689683729)
def q11EdgeS001G008082E0LogP2 : Rat := ((540692146867291845581814768839424038720328481 : Rat) / 804344448327887098464980171561705459594047345441)
def q11EdgeS001G008082E0LogP3 : Rat := ((12572599830587744781386112566739050694737685244913543678042315374129 : Rat) / 721378347985800417012474668726890444082010764582135886144264452300029489)
def q11EdgeS001G008082E0LogP4 : Rat := ((292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361 : Rat) / 646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481)
def q11EdgeS001G008082E0LogP5 : Rat := ((6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049 : Rat) / 580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649)
def q11EdgeS001G008082E0LogP6 : Rat := ((158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641 : Rat) / 520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121)
theorem q11EdgeS001G008082E0LogH6_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 6 0 = q11EdgeS001G008082E0LogH6 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082E0LogH5_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 5 1 = q11EdgeS001G008082E0LogH5 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23252787937520348993809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896852523176406689683729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH6)) = q11EdgeS001G008082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 5 0 q11EdgeS001G008082E0LogH6 q11EdgeS001G008082E0LogH5 q11EdgeS001G008082E0LogH6_exact hBridge32
theorem q11EdgeS001G008082E0LogH4_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 4 2 = q11EdgeS001G008082E0LogH4 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH4 = N3.frac (10074652846378156727465300) (88788399794464262278689171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9865377754940473586521019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23252787937520348993809 : Int) * (1 : Int) * (9865377754940473586521019 : Int) = (23252787937520348993809 : Int) * 896852523176406689683729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH5) = N3.frac (23252787937520348993809) (9865377754940473586521019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9865377754940473586521019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88788399794464262278689171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9865377754940473586521019 + (23252787937520348993809 : Int) * 9) * (88788399794464262278689171 : Int) = (10074652846378156727465300 : Int) * 9 * 9865377754940473586521019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH5)) = N3.frac (10074652846378156727465300) (88788399794464262278689171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88788399794464262278689171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88788399794464262278689171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10074652846378156727465300 : Int) * 88788399794464262278689171 = (10074652846378156727465300 : Int) * 88788399794464262278689171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH5)) = q11EdgeS001G008082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 4 1 q11EdgeS001G008082E0LogH5 q11EdgeS001G008082E0LogH4 q11EdgeS001G008082E0LogH5_exact hBridge32
theorem q11EdgeS001G008082E0LogH3_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 3 3 = q11EdgeS001G008082E0LogH3 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH3 = N3.frac (81269946747727592114583055617512811911440423492559) (557410702691225759236231258892261883498674810390613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E0LogH4 = N3.frac (10074652846378156727465300) (88788399794464262278689171) := rfl
  have hInt19 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88788399794464262278689171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79630100384460822748033036984608840499810687198659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23252787937520348993809 : Int) * (10074652846378156727465300 : Int) * (79630100384460822748033036984608840499810687198659 : Int) = (234263766180967052364288376129138773089962327700 : Int) * 896852523176406689683729 * 88788399794464262278689171 := rfl
  have hBridge23 : ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH4) = N3.frac (234263766180967052364288376129138773089962327700) (79630100384460822748033036984608840499810687198659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79630100384460822748033036984608840499810687198659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557410702691225759236231258892261883498674810390613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79630100384460822748033036984608840499810687198659 + (234263766180967052364288376129138773089962327700 : Int) * 7) * (557410702691225759236231258892261883498674810390613 : Int) = (81269946747727592114583055617512811911440423492559 : Int) * 7 * 79630100384460822748033036984608840499810687198659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH4)) = N3.frac (81269946747727592114583055617512811911440423492559) (557410702691225759236231258892261883498674810390613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557410702691225759236231258892261883498674810390613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557410702691225759236231258892261883498674810390613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81269946747727592114583055617512811911440423492559 : Int) * 557410702691225759236231258892261883498674810390613 = (81269946747727592114583055617512811911440423492559 : Int) * 557410702691225759236231258892261883498674810390613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH4)) = q11EdgeS001G008082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 3 2 q11EdgeS001G008082E0LogH4 q11EdgeS001G008082E0LogH3 q11EdgeS001G008082E0LogH4_exact hBridge32
theorem q11EdgeS001G008082E0LogH2_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 2 4 = q11EdgeS001G008082E0LogH2 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH2 = N3.frac (509363959341252095345150566737542836020750586198016327192180190050163272032) (2499575975770798444948224727138675388744167299277100845489876327219602179385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E0LogH3 = N3.frac (81269946747727592114583055617512811911440423492559) (557410702691225759236231258892261883498674810390613) := rfl
  have hInt19 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557410702691225759236231258892261883498674810390613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (499915195154159688989644945427735077748833459855420169097975265443920435877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23252787937520348993809 : Int) * (81269946747727592114583055617512811911440423492559 : Int) * (499915195154159688989644945427735077748833459855420169097975265443920435877 : Int) = (1889752837418481271101124261961551654383425268519231618840984921248567231 : Int) * 896852523176406689683729 * 557410702691225759236231258892261883498674810390613 := rfl
  have hBridge23 : ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH3) = N3.frac (1889752837418481271101124261961551654383425268519231618840984921248567231) (499915195154159688989644945427735077748833459855420169097975265443920435877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (499915195154159688989644945427735077748833459855420169097975265443920435877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2499575975770798444948224727138675388744167299277100845489876327219602179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 499915195154159688989644945427735077748833459855420169097975265443920435877 + (1889752837418481271101124261961551654383425268519231618840984921248567231 : Int) * 5) * (2499575975770798444948224727138675388744167299277100845489876327219602179385 : Int) = (509363959341252095345150566737542836020750586198016327192180190050163272032 : Int) * 5 * 499915195154159688989644945427735077748833459855420169097975265443920435877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH3)) = N3.frac (509363959341252095345150566737542836020750586198016327192180190050163272032) (2499575975770798444948224727138675388744167299277100845489876327219602179385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2499575975770798444948224727138675388744167299277100845489876327219602179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2499575975770798444948224727138675388744167299277100845489876327219602179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (509363959341252095345150566737542836020750586198016327192180190050163272032 : Int) * 2499575975770798444948224727138675388744167299277100845489876327219602179385 = (509363959341252095345150566737542836020750586198016327192180190050163272032 : Int) * 2499575975770798444948224727138675388744167299277100845489876327219602179385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH3)) = q11EdgeS001G008082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 2 3 q11EdgeS001G008082E0LogH3 q11EdgeS001G008082E0LogH2 q11EdgeS001G008082E0LogH3_exact hBridge32
theorem q11EdgeS001G008082E0LogH1_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 1 5 = q11EdgeS001G008082E0LogH1 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH1 = N3.frac (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443) (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E0LogH2 = N3.frac (509363959341252095345150566737542836020750586198016327192180190050163272032) (2499575975770798444948224727138675388744167299277100845489876327219602179385) := rfl
  have hInt19 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2499575975770798444948224727138675388744167299277100845489876327219602179385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23252787937520348993809 : Int) * (509363959341252095345150566737542836020750586198016327192180190050163272032 : Int) * (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) = (11844132129577872212843479863962511532413564830939346595236457322615008644851763929822018350849888 : Int) * 896852523176406689683729 * 2499575975770798444948224727138675388744167299277100845489876327219602179385 := rfl
  have hBridge23 : ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH2) = N3.frac (11844132129577872212843479863962511532413564830939346595236457322615008644851763929822018350849888) (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 + (11844132129577872212843479863962511532413564830939346595236457322615008644851763929822018350849888 : Int) * 3) * (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) = (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443 : Int) * 3 * 2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH2)) = N3.frac (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443) (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443 : Int) * 2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 = (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443 : Int) * 2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH2)) = q11EdgeS001G008082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 1 4 q11EdgeS001G008082E0LogH2 q11EdgeS001G008082E0LogH1 q11EdgeS001G008082E0LogH2_exact hBridge32
theorem q11EdgeS001G008082E0LogH0_exact : hsum (q11EdgeS001G008082E0LogY ^ 2) 0 6 = q11EdgeS001G008082E0LogH0 := by
  have hBridge1 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt2 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge6 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge8 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E0LogH0 = N3.frac (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172) (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E0LogH1 = N3.frac (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443) (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665) := rfl
  have hInt19 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23252787937520348993809 : Int) * (759094472376634331737841916464884159459639950673175938462314781344040455154176459280163113275425443 : Int) * (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) = (17651062790717776554600902180989331222787106986033066848833372968518791341586423143017214652313644435959545610551448082387 : Int) * 896852523176406689683729 * 2241751020741169378574995309802764943781679157526709775601234972064276339527974086051023284773726665 := rfl
  have hBridge23 : ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH1) = N3.frac (17651062790717776554600902180989331222787106986033066848833372968518791341586423143017214652313644435959545610551448082387) (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 + (17651062790717776554600902180989331222787106986033066848833372968518791341586423143017214652313644435959545610551448082387 : Int) * 1) * (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) = (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172 : Int) * 1 * 2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH1)) = N3.frac (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172) (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172 : Int) * 2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 = (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172 : Int) * 2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082E0LogY ^ 2) * q11EdgeS001G008082E0LogH1)) = q11EdgeS001G008082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 0 5 q11EdgeS001G008082E0LogH1 q11EdgeS001G008082E0LogH0 q11EdgeS001G008082E0LogH1_exact hBridge32
theorem q11EdgeS001G008082E0LogP0_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082E0LogP0 := by
  have hBridge1 : q11EdgeS001G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082E0LogP1_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082E0LogP1 := by
  have hBridge1 : q11EdgeS001G008082E0LogP1 = N3.frac (23252787937520348993809) (896852523176406689683729) := rfl
  have hBridge2 : q11EdgeS001G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt4 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge8 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge10 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23252787937520348993809 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 1 * 896852523176406689683729 := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogP0 * (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23252787937520348993809 : Int) * 896852523176406689683729 = (23252787937520348993809 : Int) * 896852523176406689683729 := rfl
  have hBridge19 : (q11EdgeS001G008082E0LogP0 * (q11EdgeS001G008082E0LogY ^ 2)) = q11EdgeS001G008082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 0 q11EdgeS001G008082E0LogP0 q11EdgeS001G008082E0LogP1 q11EdgeS001G008082E0LogP0_exact hBridge19
theorem q11EdgeS001G008082E0LogP2_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082E0LogP2 := by
  have hBridge1 : q11EdgeS001G008082E0LogP2 = N3.frac (540692146867291845581814768839424038720328481) (804344448327887098464980171561705459594047345441) := rfl
  have hBridge2 : q11EdgeS001G008082E0LogP1 = N3.frac (23252787937520348993809) (896852523176406689683729) := rfl
  have hBridge3 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt4 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge8 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge10 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge9.trans hBridge8
  have hInt11 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (804344448327887098464980171561705459594047345441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23252787937520348993809 : Int) * (23252787937520348993809 : Int) * (804344448327887098464980171561705459594047345441 : Int) = (540692146867291845581814768839424038720328481 : Int) * 896852523176406689683729 * 896852523176406689683729 := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogP1 * (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (540692146867291845581814768839424038720328481) (804344448327887098464980171561705459594047345441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (804344448327887098464980171561705459594047345441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (804344448327887098464980171561705459594047345441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (540692146867291845581814768839424038720328481 : Int) * 804344448327887098464980171561705459594047345441 = (540692146867291845581814768839424038720328481 : Int) * 804344448327887098464980171561705459594047345441 := rfl
  have hBridge19 : (q11EdgeS001G008082E0LogP1 * (q11EdgeS001G008082E0LogY ^ 2)) = q11EdgeS001G008082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 1 q11EdgeS001G008082E0LogP1 q11EdgeS001G008082E0LogP2 q11EdgeS001G008082E0LogP1_exact hBridge19
theorem q11EdgeS001G008082E0LogP3_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082E0LogP3 := by
  have hBridge1 : q11EdgeS001G008082E0LogP3 = N3.frac (12572599830587744781386112566739050694737685244913543678042315374129) (721378347985800417012474668726890444082010764582135886144264452300029489) := rfl
  have hBridge2 : q11EdgeS001G008082E0LogP2 = N3.frac (540692146867291845581814768839424038720328481) (804344448327887098464980171561705459594047345441) := rfl
  have hBridge3 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt4 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge8 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge10 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge9.trans hBridge8
  have hInt11 : (804344448327887098464980171561705459594047345441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (721378347985800417012474668726890444082010764582135886144264452300029489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540692146867291845581814768839424038720328481 : Int) * (23252787937520348993809 : Int) * (721378347985800417012474668726890444082010764582135886144264452300029489 : Int) = (12572599830587744781386112566739050694737685244913543678042315374129 : Int) * 804344448327887098464980171561705459594047345441 * 896852523176406689683729 := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogP2 * (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (12572599830587744781386112566739050694737685244913543678042315374129) (721378347985800417012474668726890444082010764582135886144264452300029489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (721378347985800417012474668726890444082010764582135886144264452300029489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (721378347985800417012474668726890444082010764582135886144264452300029489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12572599830587744781386112566739050694737685244913543678042315374129 : Int) * 721378347985800417012474668726890444082010764582135886144264452300029489 = (12572599830587744781386112566739050694737685244913543678042315374129 : Int) * 721378347985800417012474668726890444082010764582135886144264452300029489 := rfl
  have hBridge19 : (q11EdgeS001G008082E0LogP2 * (q11EdgeS001G008082E0LogY ^ 2)) = q11EdgeS001G008082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 2 q11EdgeS001G008082E0LogP2 q11EdgeS001G008082E0LogP3 q11EdgeS001G008082E0LogP2_exact hBridge19
theorem q11EdgeS001G008082E0LogP4_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082E0LogP4 := by
  have hBridge1 : q11EdgeS001G008082E0LogP4 = N3.frac (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361) (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481) := rfl
  have hBridge2 : q11EdgeS001G008082E0LogP3 = N3.frac (12572599830587744781386112566739050694737685244913543678042315374129) (721378347985800417012474668726890444082010764582135886144264452300029489) := rfl
  have hBridge3 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt4 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge8 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge10 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge9.trans hBridge8
  have hInt11 : (721378347985800417012474668726890444082010764582135886144264452300029489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12572599830587744781386112566739050694737685244913543678042315374129 : Int) * (23252787937520348993809 : Int) * (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 : Int) = (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361 : Int) * 721378347985800417012474668726890444082010764582135886144264452300029489 * 896852523176406689683729 := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogP3 * (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361) (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361 : Int) * 646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 = (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361 : Int) * 646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 := rfl
  have hBridge19 : (q11EdgeS001G008082E0LogP3 * (q11EdgeS001G008082E0LogY ^ 2)) = q11EdgeS001G008082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 3 q11EdgeS001G008082E0LogP3 q11EdgeS001G008082E0LogP4 q11EdgeS001G008082E0LogP3_exact hBridge19
theorem q11EdgeS001G008082E0LogP5_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082E0LogP5 := by
  have hBridge1 : q11EdgeS001G008082E0LogP5 = N3.frac (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049) (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649) := rfl
  have hBridge2 : q11EdgeS001G008082E0LogP4 = N3.frac (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361) (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481) := rfl
  have hBridge3 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt4 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge8 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge10 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge9.trans hBridge8
  have hInt11 : (646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292347997683961095144059237289274659767856592231503135973089470895162344933725676539767361 : Int) * (23252787937520348993809 : Int) * (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 : Int) = (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049 : Int) * 646969991555893038549782196191274154049546654408862850101366514304264455852229173463498783484481 * 896852523176406689683729 := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogP4 * (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049) (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049 : Int) * 580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 = (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049 : Int) * 580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 := rfl
  have hBridge19 : (q11EdgeS001G008082E0LogP4 * (q11EdgeS001G008082E0LogY ^ 2)) = q11EdgeS001G008082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 4 q11EdgeS001G008082E0LogP4 q11EdgeS001G008082E0LogP5 q11EdgeS001G008082E0LogP4_exact hBridge19
theorem q11EdgeS001G008082E0LogP6_exact : (q11EdgeS001G008082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082E0LogP6 := by
  have hBridge1 : q11EdgeS001G008082E0LogP6 = N3.frac (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641) (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121) := rfl
  have hBridge2 : q11EdgeS001G008082E0LogP5 = N3.frac (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049) (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649) := rfl
  have hBridge3 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hInt4 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge8 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge10 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge9.trans hBridge8
  have hInt11 : (580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6797905994103837477980014928289179328157161030064269022820995868247968784212999392623035537224220000071289268049 : Int) * (23252787937520348993809 : Int) * (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 : Int) = (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641 : Int) * 580236669346321201676593618479860845899881699439617874003818596215297935691137506090962386270778799488612735826469709649 * 896852523176406689683729 := rfl
  have hBridge15 : (q11EdgeS001G008082E0LogP5 * (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641) (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641 : Int) * 520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 = (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641 : Int) * 520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 := rfl
  have hBridge19 : (q11EdgeS001G008082E0LogP5 * (q11EdgeS001G008082E0LogY ^ 2)) = q11EdgeS001G008082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0LogY ^ 2) 5 q11EdgeS001G008082E0LogP5 q11EdgeS001G008082E0LogP6 q11EdgeS001G008082E0LogP5_exact hBridge19
def q11EdgeS001G008082E0LogPositive : QI := ⟨((1929177100391 : Rat) / 1099511627776), ((1929177100615 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082E0LogPositive_exact : logPos q11EdgeS001G008082E0LogArgument q11EdgeS001G008082E0LogK = q11EdgeS001G008082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082E0LogArgument q11EdgeS001G008082E0LogK q11EdgeS001G008082E0LogDown q11EdgeS001G008082E0LogUp q11EdgeS001G008082E0LogY q11EdgeS001G008082E0LogH0 q11EdgeS001G008082E0LogP6 q11EdgeS001G008082E0LogPositive
    q11EdgeS001G008082E0LogDown_exact q11EdgeS001G008082E0LogUp_exact q11EdgeS001G008082E0LogY_exact q11EdgeS001G008082E0LogH0_exact q11EdgeS001G008082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0LogDown = N3.frac (397267165335) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082E0LogUp = N3.frac (794534330671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082E0LogY = N3.frac (-152488648553) (947022979223) := rfl
  have hBridge7 : q11EdgeS001G008082E0LogH0 = N3.frac (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172) (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785) := rfl
  have hBridge8 : q11EdgeS001G008082E0LogP6 = N3.frac (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641) (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397267165335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397267165334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947022979223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947022979222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152488648553 : Int) * 1 < (0 : Int) * 947022979223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152488648552 rfl
  have hBridge16 : q11EdgeS001G008082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082E0LogY) = N3.frac (152488648553) (947022979223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152488648553) (947022979223))
  have hInt18 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152488648553 : Int) * (2028171122075720740363997790213707162265877195544309000272064808854526138511377881748201883080562184664002675249268992016172 : Int) * (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) = (-309273073439548239831538620325966614230020290815613392681721672021056958838813700401679150188764643962890990336337570993714615000399116 : Int) * 947022979223 * 2010520059285002963809396888032717831043090088558275933423231435886007347169791458605184668428248540228043129638717543933785 := rfl
  have hBridge22 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0) = N3.frac (-309273073439548239831538620325966614230020290815613392681721672021056958838813700401679150188764643962890990336337570993714615000399116) (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-309273073439548239831538620325966614230020290815613392681721672021056958838813700401679150188764643962890990336337570993714615000399116 : Int) * (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) = (-618546146879096479663077240651933228460040581631226785363443344042113917677627400803358300377529287925781980672675141987429230000798232 : Int) * 1 * 1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) = N3.frac (-618546146879096479663077240651933228460040581631226785363443344042113917677627400803358300377529287925781980672675141987429230000798232) (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492818182815265046446567401688758549468358378235002943455550819363159395350628437745572837425773530311712735974473374266899960332345241520653215061280508983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152488648553 : Int) * (158070266500094988777422295969935114091148672193233870432786758820151202729062765203946522806178981960921686873989296003811677242508641 : Int) * (492818182815265046446567401688758549468358378235002943455550819363159395350628437745572837425773530311712735974473374266899960332345241520653215061280508983 : Int) = (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * 947022979223 * 520386720942722560564541771993122602269920250719503108852337178704391506111013946033105419990438290783908208767616233007711991718867750269601121 := rfl
  have hBridge32 : ((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) = N3.frac (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473) (492818182815265046446567401688758549468358378235002943455550819363159395350628437745572837425773530311712735974473374266899960332345241520653215061280508983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947022979223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152488648553 : Int) * (-152488648553 : Int) * (896852523176406689683729 : Int) = (23252787937520348993809 : Int) * 947022979223 * 947022979223 := rfl
  have hBridge37 : (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) = N3.frac (23252787937520348993809) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082E0LogY ^ 2) = (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogY) := pow_two q11EdgeS001G008082E0LogY
  have hBridge39 : (q11EdgeS001G008082E0LogY ^ 2) = N3.frac (23252787937520348993809) (896852523176406689683729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 896852523176406689683729 - (23252787937520348993809 : Int) * 1) * (896852523176406689683729 : Int) = (873599735238886340689920 : Int) * 1 * 896852523176406689683729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2)) = N3.frac (873599735238886340689920) (896852523176406689683729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (492818182815265046446567401688758549468358378235002943455550819363159395350628437745572837425773530311712735974473374266899960332345241520653215061280508983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (896852523176406689683729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (480040834922914317593901592357958125895621261779330087821042352480728593173505964855595028936282776484479395012337985851101277129499069196506485787291811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (873599735238886340689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * 896852523176406689683729 * (480040834922914317593901592357958125895621261779330087821042352480728593173505964855595028936282776484479395012337985851101277129499069196506485787291811840 : Int) = (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * 492818182815265046446567401688758549468358378235002943455550819363159395350628437745572837425773530311712735974473374266899960332345241520653215061280508983 * (873599735238886340689920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))) = N3.frac (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473) (480040834922914317593901592357958125895621261779330087821042352480728593173505964855595028936282776484479395012337985851101277129499069196506485787291811840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (480040834922914317593901592357958125895621261779330087821042352480728593173505964855595028936282776484479395012337985851101277129499069196506485787291811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * (240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 : Int) = (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * 1 * 480040834922914317593901592357958125895621261779330087821042352480728593173505964855595028936282776484479395012337985851101277129499069196506485787291811840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2)))) = N3.frac (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473) (240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G008082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G008082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((794534330671 : Int) * 549755813888 - (397267165335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G008082E0LogUp - q11EdgeS001G008082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794534330670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397267165335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (794534330670 : Int) = (1 : Int) * 1099511627776 * (397267165335 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082E0LogUp - q11EdgeS001G008082E0LogDown) / q11EdgeS001G008082E0LogDown) = N3.frac (1) (794534330670) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-618546146879096479663077240651933228460040581631226785363443344042113917677627400803358300377529287925781980672675141987429230000798232 : Int) * 240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 - (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * 1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055) * (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 : Int) = (-18012058343788405398730923370470843650398546171380134913939613905392663559671771716065154199590610334013744046882392545447165581499531951653234448934603209311 : Int) * 1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 * 240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) = N3.frac (-18012058343788405398730923370470843650398546171380134913939613905392663559671771716065154199590610334013744046882392545447165581499531951653234448934603209311) (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18012058343788405398730923370470843650398546171380134913939613905392663559671771716065154199590610334013744046882392545447165581499531951653234448934603209311 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520) * (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 : Int) = (9277533366669755038984290790432130833024076690661174381452678486537796627848369410969819150008435028460320368853399981049584330348295760268596174329964468196970609458112977 : Int) * 55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogK : Rat) * L2.lo)) = N3.frac (9277533366669755038984290790432130833024076690661174381452678486537796627848369410969819150008435028460320368853399981049584330348295760268596174329964468196970609458112977) (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11088943286719320736419126783468832708188851147102525028666078342304830502307987788164245168428132136791474024785007473160439501691428498439299821686440853504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-618546146879096479663077240651933228460040581631226785363443344042113917677627400803358300377529287925781980672675141987429230000798232 : Int) * 240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 + (24103921315012034084796827631425783866859127882146643372961158074118009687272306482262958684797826117054313889683666955409126199430368309514646473 : Int) * 1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055) * (11088943286719320736419126783468832708188851147102525028666078342304830502307987788164245168428132136791474024785007473160439501691428498439299821686440853504 : Int) = (-3602411666530478750239072724658941856935966804978243566477572933416921705885850248109069720957024684327429676160659905682662289620103129503280857987767307757 : Int) * 1904008696331686090031159890027569395852141929354441379322969835372594792535202764355900664809003361378662168441795100105170461742749055 * 240020417461457158796950796178979062947810630889665043910521176240364296586752982427797514468141388242239697506168992925550638564749534598253242893645905920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) = N3.frac (-3602411666530478750239072724658941856935966804978243566477572933416921705885850248109069720957024684327429676160659905682662289620103129503280857987767307757) (11088943286719320736419126783468832708188851147102525028666078342304830502307987788164245168428132136791474024785007473160439501691428498439299821686440853504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11088943286719320736419126783468832708188851147102525028666078342304830502307987788164245168428132136791474024785007473160439501691428498439299821686440853504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794534330670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3602411666530478750239072724658941856935966804978243566477572933416921705885850248109069720957024684327429676160659905682662289620103129503280857987767307757 : Int) * 794534330670 + (1 : Int) * 11088943286719320736419126783468832708188851147102525028666078342304830502307987788164245168428132136791474024785007473160439501691428498439299821686440853504) * (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 : Int) = (-18012058332582611094495253228199482034771649559026211516542508565823456221678682292418640544611151045231991452602975914668757180499579086076913505031232013729 : Int) * 11088943286719320736419126783468832708188851147102525028666078342304830502307987788164245168428132136791474024785007473160439501691428498439299821686440853504 * 794534330670 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogUp - q11EdgeS001G008082E0LogDown) / q11EdgeS001G008082E0LogDown)) = N3.frac (-18012058332582611094495253228199482034771649559026211516542508565823456221678682292418640544611151045231991452602975914668757180499579086076913505031232013729) (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18012058332582611094495253228199482034771649559026211516542508565823456221678682292418640544611151045231991452602975914668757180499579086076913505031232013729 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520) * (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 : Int) = (9277533367738422861288253907227875865017292586705519845016591651322775991616287101130674072542812994921904104491621589481427183071582196127678161370364269742932895198516783 : Int) * 55444716433596603682095633917344163540944255735512625143330391711524152511539938940821225842140660683957370123925037365802197508457142492196499108432204267520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogUp - q11EdgeS001G008082E0LogDown) / q11EdgeS001G008082E0LogDown)) + ((q11EdgeS001G008082E0LogK : Rat) * L2.hi)) = N3.frac (9277533367738422861288253907227875865017292586705519845016591651322775991616287101130674072542812994921904104491621589481427183071582196127678161370364269742932895198516783) (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929177100391 : Int) * 5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 ≤ (9277533366669755038984290790432130833024076690661174381452678486537796627848369410969819150008435028460320368853399981049584330348295760268596174329964468196970609458112977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4204044798757845158038586865106436791481093590019525553121795218621236182623229187922302898860092946194096922576344715370238662362961472608290115007706597320580630579249152 rfl
  have hInt115 : (9277533366669755038984290790432130833024076690661174381452678486537796627848369410969819150008435028460320368853399981049584330348295760268596174329964468196970609458112977 : Int) * 1099511627776 < ((1929177100391 : Int)+1) * 5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083575405557016490720838671749657906561228162100742805426406505576547527049692845465951823939271208998981130318727970424801230640229759328784461220645402679419369420750847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogK : Rat) * L2.lo))) = N3.frac (1929177100391) 1099511627776 := root129_rdn_cert (1929177100391 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929177100615 : Int)-1) * 5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 < (9277533367738422861288253907227875865017292586705519845016591651322775991616287101130674072542812994921904104491621589481427183071582196127678161370364269742932895198516783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77436089807302688642717583723326776760022990839143621921192013547485120309230893897800938406554480645594055687557532288446114371969274471182087713564672057602737184964607 rfl
  have hInt119 : (9277533367738422861288253907227875865017292586705519845016591651322775991616287101130674072542812994921904104491621589481427183071582196127678161370364269742932895198516783 : Int) * 1099511627776 ≤ (1929177100615 : Int) * 5287620204314861648759425536856094698042321752120268358548201724197783709672922033388254722799364155193078052895072685795039893003191231937074576228352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5210184114507558960116707953132767921282298761281124736627009710650298589363691139490453784392809674547483997207515153506593778631221957465892488514787327942397262815035392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogUp - q11EdgeS001G008082E0LogDown) / q11EdgeS001G008082E0LogDown)) + ((q11EdgeS001G008082E0LogK : Rat) * L2.hi))) = N3.frac (1929177100615) 1099511627776 := root129_rup_cert (1929177100615 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082E0LogPositive.lo = N3.frac (1929177100391) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082E0LogPositive.hi = N3.frac (1929177100615) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929177100391 : Int) * 1099511627776 = (1929177100391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogK : Rat) * L2.lo))) = q11EdgeS001G008082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929177100615 : Int) * 1099511627776 = (1929177100615 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082E0LogY * q11EdgeS001G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E0LogY) * q11EdgeS001G008082E0LogP6) / ((1 : Rat) - (q11EdgeS001G008082E0LogY ^ 2))))) + ((q11EdgeS001G008082E0LogUp - q11EdgeS001G008082E0LogDown) / q11EdgeS001G008082E0LogDown)) + ((q11EdgeS001G008082E0LogK : Rat) * L2.hi))) = q11EdgeS001G008082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082E0LogValue : QI := ⟨((1929177100391 : Rat) / 1099511627776), ((1929177100615 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082E0LogValue_exact : logI q11EdgeS001G008082E0LogArgument = q11EdgeS001G008082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082E0LogArgument q11EdgeS001G008082E0LogK q11EdgeS001G008082E0LogPositive q11EdgeS001G008082E0LogValue q11EdgeS001G008082E0LogK_exact q11EdgeS001G008082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0LogArgument = N3.frac (9057848587520019096606931743045098366256401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (9057848587520019096606931743045098366256401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9057848587520019096606931743045098366256400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082E0LogPositive.lo = N3.frac (1929177100391) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082E0LogPositive.hi = N3.frac (1929177100615) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082E0LogValue.lo = N3.frac (1929177100391) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082E0LogValue.hi = N3.frac (1929177100615) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929177100391 : Int) * 1099511627776 = (1929177100391 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082E0LogPositive.lo = q11EdgeS001G008082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929177100615 : Int) * 1099511627776 = (1929177100615 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082E0LogPositive.hi = q11EdgeS001G008082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082E0AtanMagnitude : Rat := ((3007739957671457523049 : Rat) / 106531378225000000000)
def q11EdgeS001G008082E0AtanReduced : Rat := ((106531378225000000000 : Rat) / 3007739957671457523049)
def q11EdgeS001G008082E0AtanRatio : Rat := ((106531378225000000000 : Rat) / 3007739957671457523049)
def q11EdgeS001G008082E0AtanDown : Rat := ((38943688859 : Rat) / 1099511627776)
def q11EdgeS001G008082E0AtanUp : Rat := ((9735922215 : Rat) / 274877906944)
def q11EdgeS001G008082E0AtanIndex : Nat := 0
theorem q11EdgeS001G008082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082E0AtanArgument = q11EdgeS001G008082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082E0AtanArgument = N3.frac (3007739957671457523049) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (3007739957671457523049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007739957671457523049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082E0AtanMagnitude = N3.frac (3007739957671457523049) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007739957671457523049 : Int) * 106531378225000000000 = (3007739957671457523049 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082E0AtanArgument = q11EdgeS001G008082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082E0AtanMagnitude = q11EdgeS001G008082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G008082E0AtanMagnitude = N3.frac (3007739957671457523049) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (3007739957671457523049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2901208579446457523048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (3007739957671457523049 : Int) = (106531378225000000000 : Int) * 1 * (3007739957671457523049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082E0AtanMagnitude) = N3.frac (106531378225000000000) (3007739957671457523049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082E0AtanReduced = N3.frac (106531378225000000000) (3007739957671457523049) := rfl
  have hInt14 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 3007739957671457523049 = (106531378225000000000 : Int) * 3007739957671457523049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082E0AtanMagnitude) = q11EdgeS001G008082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082E0AtanIndex_exact : atIdx q11EdgeS001G008082E0AtanReduced = q11EdgeS001G008082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G008082E0AtanReduced = N3.frac (106531378225000000000) (3007739957671457523049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007739957671457523049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007739957671457523048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 3007739957671457523049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2155488931871457523048 rfl
  have hBridge13 : q11EdgeS001G008082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082E0AtanIndex]
theorem q11EdgeS001G008082E0AtanRatio_exact : (q11EdgeS001G008082E0AtanReduced - (q11EdgeS001G008082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082E0AtanReduced * ((q11EdgeS001G008082E0AtanIndex : Rat) / 4)) = q11EdgeS001G008082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G008082E0AtanReduced = N3.frac (106531378225000000000) (3007739957671457523049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 3007739957671457523049) * (3007739957671457523049 : Int) = (106531378225000000000 : Int) * 3007739957671457523049 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082E0AtanReduced - ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (3007739957671457523049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007739957671457523049 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082E0AtanReduced * ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082E0AtanReduced * ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (3007739957671457523049 : Int) = (106531378225000000000 : Int) * 3007739957671457523049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082E0AtanReduced - ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082E0AtanReduced * ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (3007739957671457523049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082E0AtanRatio = N3.frac (106531378225000000000) (3007739957671457523049) := rfl
  have hInt35 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007739957671457523049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 3007739957671457523049 = (106531378225000000000 : Int) * 3007739957671457523049 := rfl
  have hBridge38 : ((q11EdgeS001G008082E0AtanReduced - ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082E0AtanReduced * ((q11EdgeS001G008082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082E0AtanDown_exact : rdn q11EdgeS001G008082E0AtanRatio = q11EdgeS001G008082E0AtanDown := by
  have hBridge1 : q11EdgeS001G008082E0AtanRatio = N3.frac (106531378225000000000) (3007739957671457523049) := rfl
  have hInt2 : 0 < (3007739957671457523049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38943688859 : Int) * 3007739957671457523049 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051399654944922988909 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((38943688859 : Int)+1) * 3007739957671457523049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1956340302726534534139 rfl
  have hBridge5 : (rdn q11EdgeS001G008082E0AtanRatio) = N3.frac (38943688859) 1099511627776 := root129_rdn_cert (38943688859 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38943688859 : Int) * 1099511627776 = (38943688859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082E0AtanRatio) = q11EdgeS001G008082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082E0AtanUp_exact : rup q11EdgeS001G008082E0AtanRatio = q11EdgeS001G008082E0AtanUp := by
  have hBridge1 : q11EdgeS001G008082E0AtanRatio = N3.frac (106531378225000000000) (3007739957671457523049) := rfl
  have hInt2 : 0 < (3007739957671457523049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38943688860 : Int)-1) * 3007739957671457523049 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051399654944922988908 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (38943688860 : Int) * 3007739957671457523049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1956340302726534534140 rfl
  have hBridge5 : (rup q11EdgeS001G008082E0AtanRatio) = N3.frac (38943688860) 1099511627776 := root129_rup_cert (38943688860 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082E0AtanUp = N3.frac (9735922215) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38943688860 : Int) * 274877906944 = (9735922215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082E0AtanRatio) = q11EdgeS001G008082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082E0AtanH0 : Rat := ((8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G008082E0AtanH1 : Rat := ((2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G008082E0AtanH2 : Rat := ((1223328903335344017335094290202227794323536163767744051273921529699402600493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082E0AtanH3 : Rat := ((144547629806622181535433558806576844745636473125455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082E0AtanH4 : Rat := ((13284534517643401515271007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082E0AtanP1 : Rat := ((1516610901946600721881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082E0AtanP2 : Rat := ((2300108627903281749294440576227630312178161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082E0AtanP3 : Rat := ((3488369820739554362232260559934595500724564488018905588083040841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082E0AtanP4 : Rat := ((5290499700155117418143505783648471792045001268138563511884588637943799032064205341921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082E0AtanP5 : Rat := ((8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082E0AtanP6 : Rat := ((12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082E0AtanH6_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 6 0 = q11EdgeS001G008082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082E0AtanH5_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 5 1 = q11EdgeS001G008082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1516610901946600721881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH6)) = q11EdgeS001G008082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E0AtanDown ^ 2) 5 0 q11EdgeS001G008082E0AtanH6 q11EdgeS001G008082E0AtanH5 q11EdgeS001G008082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0c1af3ccdc8c7bc : q11EdgeS001G008082E0AtanH4 = N3.frac (13284534517643401515271007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanH4_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 4 2 = q11EdgeS001G008082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH4 = N3.frac (13284534517643401515271007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0c1af3ccdc8c7bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1516610901946600721881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1516610901946600721881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH5) = N3.frac (-1516610901946600721881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1516610901946600721881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284534517643401515271007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH5)) = N3.frac (13284534517643401515271007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284534517643401515271007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284534517643401515271007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH5)) = q11EdgeS001G008082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E0AtanDown ^ 2) 4 1 q11EdgeS001G008082E0AtanH5 q11EdgeS001G008082E0AtanH4 q11EdgeS001G008082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aced1c6262f98649 : q11EdgeS001G008082E0AtanH3 = N3.frac (144547629806622181535433558806576844745636473125455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanH3_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 3 3 = q11EdgeS001G008082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH3 = N3.frac (144547629806622181535433558806576844745636473125455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aced1c6262f98649
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E0AtanH4 = N3.frac (13284534517643401515271007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0c1af3ccdc8c7bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1516610901946600721881 : Int) * (13284534517643401515271007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20147469876743909533034233190739171471549804167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH4) = N3.frac (-20147469876743909533034233190739171471549804167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20147469876743909533034233190739171471549804167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144547629806622181535433558806576844745636473125455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH4)) = N3.frac (144547629806622181535433558806576844745636473125455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144547629806622181535433558806576844745636473125455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144547629806622181535433558806576844745636473125455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH4)) = q11EdgeS001G008082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E0AtanDown ^ 2) 3 2 q11EdgeS001G008082E0AtanH4 q11EdgeS001G008082E0AtanH3 q11EdgeS001G008082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_95eb119d1f8ad211 : q11EdgeS001G008082E0AtanH2 = N3.frac (1223328903335344017335094290202227794323536163767744051273921529699402600493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanH2_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 2 4 = q11EdgeS001G008082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH2 = N3.frac (1223328903335344017335094290202227794323536163767744051273921529699402600493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95eb119d1f8ad211
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E0AtanH3 = N3.frac (144547629806622181535433558806576844745636473125455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aced1c6262f98649
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1516610901946600721881 : Int) * (144547629806622181535433558806576844745636473125455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-219222511215264613226175562522947428982035353411977340870313559276580855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH3) = N3.frac (-219222511215264613226175562522947428982035353411977340870313559276580855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-219222511215264613226175562522947428982035353411977340870313559276580855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223328903335344017335094290202227794323536163767744051273921529699402600493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH3)) = N3.frac (1223328903335344017335094290202227794323536163767744051273921529699402600493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223328903335344017335094290202227794323536163767744051273921529699402600493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223328903335344017335094290202227794323536163767744051273921529699402600493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH3)) = q11EdgeS001G008082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E0AtanDown ^ 2) 2 3 q11EdgeS001G008082E0AtanH3 q11EdgeS001G008082E0AtanH2 q11EdgeS001G008082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_637219417f492c5c : q11EdgeS001G008082E0AtanH1 = N3.frac (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanH1_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 1 5 = q11EdgeS001G008082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH1 = N3.frac (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_637219417f492c5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E0AtanH2 = N3.frac (1223328903335344017335094290202227794323536163767744051273921529699402600493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95eb119d1f8ad211
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1516610901946600721881 : Int) * (1223328903335344017335094290202227794323536163767744051273921529699402600493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1855313951464762018270665685814431000336891002418943587031088284719446834778634056754122446487333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH2) = N3.frac (-1855313951464762018270665685814431000336891002418943587031088284719446834778634056754122446487333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1855313951464762018270665685814431000336891002418943587031088284719446834778634056754122446487333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH2)) = N3.frac (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH2)) = q11EdgeS001G008082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E0AtanDown ^ 2) 1 4 q11EdgeS001G008082E0AtanH2 q11EdgeS001G008082E0AtanH1 q11EdgeS001G008082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_653543a8d7850372 : q11EdgeS001G008082E0AtanH0 = N3.frac (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanH0_exact : hsum (-q11EdgeS001G008082E0AtanDown ^ 2) 0 6 = q11EdgeS001G008082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge8 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (-1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E0AtanH0 = N3.frac (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_653543a8d7850372
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E0AtanH1 = N3.frac (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_637219417f492c5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1516610901946600721881 : Int) * (2465209712537186383147979404940018261365786832319515005701801968749944336441861201219767087965257947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3738763925618542530026741388000045704289161562052211921149647227190564498432142562553286610350973434891678647078572038307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH1) = N3.frac (-3738763925618542530026741388000045704289161562052211921149647227190564498432142562553286610350973434891678647078572038307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3738763925618542530026741388000045704289161562052211921149647227190564498432142562553286610350973434891678647078572038307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH1)) = N3.frac (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082E0AtanDown ^ 2)) * q11EdgeS001G008082E0AtanH1)) = q11EdgeS001G008082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E0AtanDown ^ 2) 0 5 q11EdgeS001G008082E0AtanH1 q11EdgeS001G008082E0AtanH0 q11EdgeS001G008082E0AtanH1_exact hBridge33
theorem q11EdgeS001G008082E0AtanP0_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93b139717d3b2a80 : q11EdgeS001G008082E0AtanP1 = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanP1_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP1 = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93b139717d3b2a80
  have hBridge2 : q11EdgeS001G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge10 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1516610901946600721881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0AtanP0 * (q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1516610901946600721881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1516610901946600721881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E0AtanP0 * (q11EdgeS001G008082E0AtanDown ^ 2)) = q11EdgeS001G008082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0AtanDown ^ 2) 0 q11EdgeS001G008082E0AtanP0 q11EdgeS001G008082E0AtanP1 q11EdgeS001G008082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0849af01e424aec8 : q11EdgeS001G008082E0AtanP2 = N3.frac (2300108627903281749294440576227630312178161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanP2_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP2 = N3.frac (2300108627903281749294440576227630312178161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0849af01e424aec8
  have hBridge2 : q11EdgeS001G008082E0AtanP1 = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93b139717d3b2a80
  have hBridge3 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge10 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1516610901946600721881 : Int) * (1516610901946600721881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2300108627903281749294440576227630312178161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0AtanP1 * (q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (2300108627903281749294440576227630312178161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2300108627903281749294440576227630312178161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2300108627903281749294440576227630312178161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E0AtanP1 * (q11EdgeS001G008082E0AtanDown ^ 2)) = q11EdgeS001G008082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0AtanDown ^ 2) 1 q11EdgeS001G008082E0AtanP1 q11EdgeS001G008082E0AtanP2 q11EdgeS001G008082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7a508f055207aa1 : q11EdgeS001G008082E0AtanP3 = N3.frac (3488369820739554362232260559934595500724564488018905588083040841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanP3_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP3 = N3.frac (3488369820739554362232260559934595500724564488018905588083040841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7a508f055207aa1
  have hBridge2 : q11EdgeS001G008082E0AtanP2 = N3.frac (2300108627903281749294440576227630312178161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0849af01e424aec8
  have hBridge3 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge10 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2300108627903281749294440576227630312178161 : Int) * (1516610901946600721881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3488369820739554362232260559934595500724564488018905588083040841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0AtanP2 * (q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (3488369820739554362232260559934595500724564488018905588083040841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3488369820739554362232260559934595500724564488018905588083040841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3488369820739554362232260559934595500724564488018905588083040841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E0AtanP2 * (q11EdgeS001G008082E0AtanDown ^ 2)) = q11EdgeS001G008082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0AtanDown ^ 2) 2 q11EdgeS001G008082E0AtanP2 q11EdgeS001G008082E0AtanP3 q11EdgeS001G008082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b89d3fb91a29597 : q11EdgeS001G008082E0AtanP4 = N3.frac (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanP4_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP4 = N3.frac (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b89d3fb91a29597
  have hBridge2 : q11EdgeS001G008082E0AtanP3 = N3.frac (3488369820739554362232260559934595500724564488018905588083040841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7a508f055207aa1
  have hBridge3 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge10 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3488369820739554362232260559934595500724564488018905588083040841 : Int) * (1516610901946600721881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0AtanP3 * (q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E0AtanP3 * (q11EdgeS001G008082E0AtanDown ^ 2)) = q11EdgeS001G008082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0AtanDown ^ 2) 3 q11EdgeS001G008082E0AtanP3 q11EdgeS001G008082E0AtanP4 q11EdgeS001G008082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e434ad73cae0cf48 : q11EdgeS001G008082E0AtanP5 = N3.frac (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanP5_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP5 = N3.frac (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e434ad73cae0cf48
  have hBridge2 : q11EdgeS001G008082E0AtanP4 = N3.frac (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b89d3fb91a29597
  have hBridge3 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge10 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5290499700155117418143505783648471792045001268138563511884588637943799032064205341921 : Int) * (1516610901946600721881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0AtanP4 * (q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E0AtanP4 * (q11EdgeS001G008082E0AtanDown ^ 2)) = q11EdgeS001G008082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0AtanDown ^ 2) 4 q11EdgeS001G008082E0AtanP4 q11EdgeS001G008082E0AtanP5 q11EdgeS001G008082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae6e6063bb87991d : q11EdgeS001G008082E0AtanP6 = N3.frac (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanP6_exact : (q11EdgeS001G008082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G008082E0AtanP6 = N3.frac (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae6e6063bb87991d
  have hBridge2 : q11EdgeS001G008082E0AtanP5 = N3.frac (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e434ad73cae0cf48
  have hBridge3 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38943688859 : Int) * (38943688859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1516610901946600721881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E0AtanDown ^ 2) = (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanDown) := pow_two q11EdgeS001G008082E0AtanDown
  have hBridge10 : (q11EdgeS001G008082E0AtanDown ^ 2) = N3.frac (1516610901946600721881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8023629522000473302569464249528779373460196010110033314262534847690625964818153064719386723024035031273401 : Int) * (1516610901946600721881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E0AtanP5 * (q11EdgeS001G008082E0AtanDown ^ 2)) = N3.frac (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E0AtanP5 * (q11EdgeS001G008082E0AtanDown ^ 2)) = q11EdgeS001G008082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E0AtanDown ^ 2) 5 q11EdgeS001G008082E0AtanP5 q11EdgeS001G008082E0AtanP6 q11EdgeS001G008082E0AtanP5_exact hBridge19
def q11EdgeS001G008082E0AtanSeries : QI := ⟨((5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Rat) / (45045 * 2 ^ 520)), ((5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082E0AtanShifted : QI := ⟨((5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Rat) / (45045 * 2 ^ 520)), ((5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082E0AtanPositive : QI := ⟨((4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G008082E0AtanValue : QI := ⟨((211022676271 : Rat) / 137438953472), ((844090705085 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9e192db96ab0b1f0 : q11EdgeS001G008082E0AtanSeries.lo = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd0eba59f7e1b4b7 : q11EdgeS001G008082E0AtanSeries.hi = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanSeries_exact : atser q11EdgeS001G008082E0AtanRatio = q11EdgeS001G008082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082E0AtanRatio q11EdgeS001G008082E0AtanDown q11EdgeS001G008082E0AtanUp q11EdgeS001G008082E0AtanH0 q11EdgeS001G008082E0AtanP6 q11EdgeS001G008082E0AtanSeries
    q11EdgeS001G008082E0AtanDown_exact q11EdgeS001G008082E0AtanUp_exact q11EdgeS001G008082E0AtanH0_exact q11EdgeS001G008082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0AtanDown = N3.frac (38943688859) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082E0AtanUp = N3.frac (9735922215) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G008082E0AtanH0 = N3.frac (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_653543a8d7850372
  have hBridge7 : q11EdgeS001G008082E0AtanP6 = N3.frac (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae6e6063bb87991d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38943688859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38943688859 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38943688859 : Int) * (8943757063645519720627733189602436098848141410591207260037085023186153445789922596829167862505326612490512812238491492509533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (348302892317094580269475045502344925341971787384497342776066143944290360629873469088608413213289531827002994049168899987809782243392847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanH0) = N3.frac (348302892317094580269475045502344925341971787384497342776066143944290360629873469088608413213289531827002994049168899987809782243392847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38943688859 : Int) * (12168724006246510635467671790001053901765047827531787169873632635421852433733718344693606210129443198145274431861134797273987281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) = N3.frac (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) / (13 : Rat)) = N3.frac (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((348302892317094580269475045502344925341971787384497342776066143944290360629873469088608413213289531827002994049168899987809782243392847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanH0) - ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) / (13 : Rat))) = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((348302892317094580269475045502344925341971787384497342776066143944290360629873469088608413213289531827002994049168899987809782243392847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (473895001510308082642087380142932630432425973516651813475766927701936803388737842872888313933951210023483453355568029839696202045587402379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5473940674391663402911807967390686825431056369361319022420272839501380578674091649052691164028037555367753651960419869884198984321119274484548001918131695843171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanH0) + ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) / (13 : Rat))) = N3.frac (5473940674391663402911807967390686825431056369361319022420272839501380578674091649052691164028037555367753651960419869884198984321119274484548001918131695843171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9735922215 : Int) * 1099511627776 - (38943688859 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082E0AtanUp - q11EdgeS001G008082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5473940674391663402911807967390686825431056369361319022420272839501380578674091649052691164028037555367753651960419869884198984321119274484548001918131695843171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanH0) + ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G008082E0AtanUp - q11EdgeS001G008082E0AtanDown)) = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082E0AtanSeries.lo = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e192db96ab0b1f0
  have hBridge52 : q11EdgeS001G008082E0AtanSeries.hi = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd0eba59f7e1b4b7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanH0) - ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) / (13 : Rat))) = q11EdgeS001G008082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanH0) + ((q11EdgeS001G008082E0AtanDown * q11EdgeS001G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G008082E0AtanUp - q11EdgeS001G008082E0AtanDown)) = q11EdgeS001G008082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_566d4574bef9c2de : q11EdgeS001G008082E0AtanShifted.lo = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c90661576eaf943 : q11EdgeS001G008082E0AtanShifted.hi = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanShifted_exact : atanS q11EdgeS001G008082E0AtanReduced = q11EdgeS001G008082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082E0AtanReduced q11EdgeS001G008082E0AtanRatio q11EdgeS001G008082E0AtanIndex q11EdgeS001G008082E0AtanSeries q11EdgeS001G008082E0AtanShifted
    q11EdgeS001G008082E0AtanIndex_exact q11EdgeS001G008082E0AtanRatio_exact q11EdgeS001G008082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0AtanSeries.lo = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e192db96ab0b1f0
  have hBridge5 : q11EdgeS001G008082E0AtanSeries.hi = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd0eba59f7e1b4b7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082E0AtanSeries.lo) = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082E0AtanSeries.hi) = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082E0AtanShifted.lo = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_566d4574bef9c2de
  have hBridge17 : q11EdgeS001G008082E0AtanShifted.hi = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c90661576eaf943
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082E0AtanSeries.lo) = q11EdgeS001G008082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082E0AtanSeries.hi) = q11EdgeS001G008082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c123ae8256c6265e : q11EdgeS001G008082E0AtanPositive.lo = N3.frac (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10c56b2afdf4f46c : q11EdgeS001G008082E0AtanPositive.hi = N3.frac (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E0AtanPositive_exact : atanP q11EdgeS001G008082E0AtanMagnitude = q11EdgeS001G008082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082E0AtanMagnitude q11EdgeS001G008082E0AtanReduced q11EdgeS001G008082E0AtanShifted q11EdgeS001G008082E0AtanPositive
    q11EdgeS001G008082E0AtanReduced_exact q11EdgeS001G008082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0AtanMagnitude = N3.frac (3007739957671457523049) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (3007739957671457523049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2901208579446457523048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082E0AtanShifted.lo = N3.frac (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_566d4574bef9c2de
  have hBridge24 : q11EdgeS001G008082E0AtanShifted.hi = N3.frac (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c90661576eaf943
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5473940674532282566360791837453270872647089545603764625756616464991831303920416519027827506386356743780248647801314273996562745649444728549021542729753536821091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082E0AtanShifted.hi) = N3.frac (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5473940674391663399627715606924251812721390824970795893523560843030983511287026840078269116544084304258637636398137984421458652567032827695453321742210997356701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082E0AtanShifted.lo) = N3.frac (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082E0AtanPositive.lo = N3.frac (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c123ae8256c6265e
  have hBridge46 : q11EdgeS001G008082E0AtanPositive.hi = N3.frac (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10c56b2afdf4f46c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082E0AtanShifted.hi) = q11EdgeS001G008082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082E0AtanShifted.lo) = q11EdgeS001G008082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082E0AtanValue_exact : atanI q11EdgeS001G008082E0AtanArgument = q11EdgeS001G008082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082E0AtanArgument q11EdgeS001G008082E0AtanMagnitude q11EdgeS001G008082E0AtanPositive q11EdgeS001G008082E0AtanValue
    q11EdgeS001G008082E0AtanMagnitude_exact q11EdgeS001G008082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0AtanArgument = N3.frac (3007739957671457523049) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (3007739957671457523049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007739957671457523049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082E0AtanPositive.lo = N3.frac (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c123ae8256c6265e
  have hBridge10 : q11EdgeS001G008082E0AtanPositive.hi = N3.frac (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10c56b2afdf4f46c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688181410168 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2927318702664679448935716996595282713634171778897018470631579952998192592641749791447485272980773150573112668211484411302958759655236647350313122850929260480112748749737951232 rfl
  have hInt13 : (4527867463075440554086161874425365632077890012310239288289657133955742468771807874332988517680496483820813898986319232735565993359558023227443140131620939252489040983782718057 : Int) * 1099511627776 < ((1688181410168 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21678895988954761759165601276701362597801040383178598213917240519614344539221515046852753195633904604121145519034456669245066766951503251430547654339577919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G008082E0AtanPositive.lo) = N3.frac (1688181410168) 1099511627776 := root129_rdn_cert (1688181410168 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688181410170 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2927318787749373818320630679432344437428119613639832574363228238689252756809039154405934247162316869701799567656507527049373657887664822110816827933215680185878453218101428223 rfl
  have hInt17 : (4527867463078122651855062521722852458906924779925929941631194798458806352992862403432397437426564312603682527658674204442862076312991728347134485744359751317913645261602030999 : Int) * 1099511627776 ≤ (1688181410170 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21678810904260392374251918439639638803853205640364494482268954828554180371932152088403779014090185475434246074011340922830168534523328490926842572053158214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G008082E0AtanPositive.hi) = N3.frac (1688181410170) 1099511627776 := root129_rup_cert (1688181410170 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082E0AtanValue.lo = N3.frac (211022676271) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G008082E0AtanValue.hi = N3.frac (844090705085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688181410168 : Int) * 137438953472 = (211022676271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082E0AtanPositive.lo) = q11EdgeS001G008082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688181410170 : Int) * 549755813888 = (844090705085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082E0AtanPositive.hi) = q11EdgeS001G008082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082E0 : EV := ⟨⟨((-11282834725 : Rat) / 68719476736), ((-90262677665 : Rat) / 549755813888)⟩, ⟨((1929177100391 : Rat) / 2199023255552), ((1929177100615 : Rat) / 2199023255552)⟩, ⟨((211022676271 : Rat) / 137438953472), ((844090705085 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G008082E0AtU_exact : edge q11EdgeS001G008082E0U q11EdgeS001G008082Y = q11EdgeS001G008082E0 := by
  refine q11Edge082_exact q11EdgeS001G008082E0U q11EdgeS001G008082Y q11EdgeS001G008082E0LogArgument q11EdgeS001G008082E0AtanArgument q11EdgeS001G008082E0LogValue q11EdgeS001G008082E0AtanValue q11EdgeS001G008082E0
    q11EdgeS001G008082E0LogArgument_exact q11EdgeS001G008082E0AtanArgument_exact q11EdgeS001G008082E0LogValue_exact q11EdgeS001G008082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E0U = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (3007739957671457523049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007739957671457523049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082E0LogValue.lo = N3.frac (1929177100391) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082E0LogValue.hi = N3.frac (1929177100615) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929177100391 : Int) * (2199023255552 : Int) = (1929177100391 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) = N3.frac (1929177100391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929177100615 : Int) * (2199023255552 : Int) = (1929177100615 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) = N3.frac (1929177100615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082E0AtanValue.lo = N3.frac (211022676271) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G008082E0AtanValue.hi = N3.frac (844090705085) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929177100391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269846155161 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269846155161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007739957671457523049 : Int) * (-269846155161 : Int) * (2752586254046476700638521589760000 : Int) = (-811627063301751699025701187805889 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) - (1 : Rat))) = N3.frac (-811627063301751699025701187805889) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537614502743452480593461248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (211022676271 : Int) * (537614502743452480593461248 : Int) = (70251676687117604996796875 : Int) * 250346261422826201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.lo) = N3.frac (70251676687117604996796875) (537614502743452480593461248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537614502743452480593461248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-811627063301751699025701187805889 : Int) * 537614502743452480593461248 + (70251676687117604996796875 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-451938478663709561442101187805889 : Int) * 2752586254046476700638521589760000 * 537614502743452480593461248 := rfl
  have hBridge57 : ((q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.lo)) = N3.frac (-451938478663709561442101187805889) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929177100615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269846154937 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269846154937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007739957671457523049 : Int) * (-269846154937 : Int) * (2752586254046476700638521589760000 : Int) = (-811627062628017948507294702642913 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) - (1 : Rat))) = N3.frac (-811627062628017948507294702642913) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (844090705085 : Int) * (2150458010973809922373844992 : Int) = (281006706748803330544140625 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.hi) = N3.frac (281006706748803330544140625) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-811627062628017948507294702642913 : Int) * 2150458010973809922373844992 + (281006706748803330544140625 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-451938477989549685410794702642913 : Int) * 2752586254046476700638521589760000 * 2150458010973809922373844992 := rfl
  have hBridge77 : ((q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.hi)) = N3.frac (-451938477989549685410794702642913) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-180525355600 : Int) * 2752586254046476700638521589760000 ≤ (-451938478663709561442101187805889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267800110184094067545222347227136 rfl
  have hInt80 : (-451938478663709561442101187805889 : Int) * 1099511627776 < ((-180525355600 : Int)+1) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1484786143862382633093299242532863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.lo))) = N3.frac (-180525355600) 1099511627776 := root129_rdn_cert (-180525355600 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-180525355330 : Int)-1) * 2752586254046476700638521589760000 < (-451938477989549685410794702642913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068720448130021833271849110208511 rfl
  have hInt84 : (-451938477989549685410794702642913 : Int) * 1099511627776 ≤ (-180525355330 : Int) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683865805916454867366672479551488 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.hi))) = N3.frac (-180525355330) 1099511627776 := root129_rup_cert (-180525355330 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082E0.g.lo = N3.frac (-11282834725) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-180525355600 : Int) * 68719476736 = (-11282834725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.lo))) = q11EdgeS001G008082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082E0.g.hi = N3.frac (-90262677665) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-180525355330 : Int) * 549755813888 = (-90262677665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E0AtanValue.hi))) = q11EdgeS001G008082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082E0.l.lo = N3.frac (1929177100391) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929177100391 : Int) * 2199023255552 = (1929177100391 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.lo) = q11EdgeS001G008082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082E0.l.hi = N3.frac (1929177100615) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929177100615 : Int) * 2199023255552 = (1929177100615 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E0LogValue.hi) = q11EdgeS001G008082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082E0.a.lo = N3.frac (211022676271) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211022676271 : Int) * 137438953472 = (211022676271 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G008082E0AtanValue.lo = q11EdgeS001G008082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082E0.a.hi = N3.frac (844090705085) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844090705085 : Int) * 549755813888 = (844090705085 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G008082E0AtanValue.hi = q11EdgeS001G008082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082E0_exact : edge (q11EdgeS001G008082X) q11EdgeS001G008082Y = q11EdgeS001G008082E0 := by
  rw [q11EdgeS001G008082E0U_exact]
  exact q11EdgeS001G008082E0AtU_exact

end Li2Lean.P0.Q11Data
end
