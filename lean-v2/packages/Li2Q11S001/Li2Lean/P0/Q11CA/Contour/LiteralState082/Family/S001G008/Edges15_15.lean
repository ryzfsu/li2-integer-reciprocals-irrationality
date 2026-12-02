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
def q11EdgeS001G008082E2U : Rat := ((504277343443195513049 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082E2LogArgument : Rat := ((265644573656644564846790360400766329276401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082E2AtanArgument : Rat := ((504277343443195513049 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082E2U_exact : q11EdgeS001G008082X - 2 = q11EdgeS001G008082E2U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 1 - (2 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (504277343443195513049 : Int) * 1251731307114131005000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082X - (2 : Rat)) = N3.frac (504277343443195513049) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082E2U = N3.frac (504277343443195513049) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (504277343443195513049 : Int) * 1251731307114131005000 = (504277343443195513049 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X - (2 : Rat)) = q11EdgeS001G008082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082E2LogArgument_exact : q11EdgeS001G008082E2U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082E2LogArgument := by
  have hBridge1 : q11EdgeS001G008082E2U = N3.frac (504277343443195513049) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (504277343443195513049 : Int) * (504277343443195513049 : Int) * (1566831265209650953128772956302310025000000 : Int) = (254295639110126560696165360400766329276401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082E2U * q11EdgeS001G008082E2U) = N3.frac (254295639110126560696165360400766329276401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2U ^ 2) = (q11EdgeS001G008082E2U * q11EdgeS001G008082E2U) := pow_two q11EdgeS001G008082E2U
  have hBridge8 : (q11EdgeS001G008082E2U ^ 2) = N3.frac (254295639110126560696165360400766329276401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((254295639110126560696165360400766329276401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (265644573656644564846790360400766329276401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082E2U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (265644573656644564846790360400766329276401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082E2LogArgument = N3.frac (265644573656644564846790360400766329276401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265644573656644564846790360400766329276401 : Int) * 1566831265209650953128772956302310025000000 = (265644573656644564846790360400766329276401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082E2U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082E2AtanArgument_exact : q11EdgeS001G008082E2U / q11EdgeS001G008082Y = q11EdgeS001G008082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G008082E2U = N3.frac (504277343443195513049) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (504277343443195513049 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (504277343443195513049 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082E2U / q11EdgeS001G008082Y) = N3.frac (504277343443195513049) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082E2AtanArgument = N3.frac (504277343443195513049) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (504277343443195513049 : Int) * 106531378225000000000 = (504277343443195513049 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082E2U / q11EdgeS001G008082Y) = q11EdgeS001G008082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082E2LogK : Int := -2
def q11EdgeS001G008082E2LogDown : Rat := ((372828018021 : Rat) / 549755813888)
def q11EdgeS001G008082E2LogUp : Rat := ((745656036043 : Rat) / 1099511627776)
def q11EdgeS001G008082E2LogY : Rat := ((-176927795867 : Rat) / 922583831909)
theorem q11EdgeS001G008082E2LogK_exact : logRed q11EdgeS001G008082E2LogArgument = q11EdgeS001G008082E2LogK := by
  have hBridge1 : q11EdgeS001G008082E2LogArgument = N3.frac (265644573656644564846790360400766329276401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (258629673518381693569966792943928573683601 : Int) * 265644573656644564846790360400766329276401 + (-43848735267326155200936529993465206655418 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082E2LogArgument.num = (265644573656644564846790360400766329276401 : Int) ∧ q11EdgeS001G008082E2LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (258629673518381693569966792943928573683601) (-43848735267326155200936529993465206655418) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 265644573656644564846790360400766329276401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (265644573656644564846790360400766329276401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 265644573656644564846790360400766329276401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195853908151206369141096619537788753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (265644573656644564846790360400766329276401 : Int) * 8 * (195853908151206369141096619537788753125000 : Int) = (265644573656644564846790360400766329276401 : Int) * 1566831265209650953128772956302310025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G008082E2LogArgument / pow2z (-3 : Int)) = N3.frac (265644573656644564846790360400766329276401) (195853908151206369141096619537788753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (195853908151206369141096619537788753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195853908151206369141096619537788753124999 rfl
  have hInt42 : (4 : Int) * 195853908151206369141096619537788753125000 < (265644573656644564846790360400766329276401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13518088365108217975984603051143975329202 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G008082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 265644573656644564846790360400766329276401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G008082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G008082E2LogDown_exact : rdn (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK) = q11EdgeS001G008082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G008082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G008082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G008082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G008082E2LogArgument = N3.frac (265644573656644564846790360400766329276401) (1566831265209650953128772956302310025000000) := rfl
  have hInt11 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265644573656644564846790360400766329276401 : Int) * 4 * (391707816302412738282193239075577506250000 : Int) = (265644573656644564846790360400766329276401 : Int) * 1566831265209650953128772956302310025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK) = N3.frac (265644573656644564846790360400766329276401) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (391707816302412738282193239075577506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (745656036042 : Int) * 391707816302412738282193239075577506250000 ≤ (265644573656644564846790360400766329276401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353806064850662170324734658193587470414176 rfl
  have hInt19 : (265644573656644564846790360400766329276401 : Int) * 1099511627776 < ((745656036042 : Int)+1) * 391707816302412738282193239075577506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37901751451750567957458580881990035835823 rfl
  have hBridge20 : (rdn (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK)) = N3.frac (745656036042) 1099511627776 := root129_rdn_cert (745656036042 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G008082E2LogDown = N3.frac (372828018021) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (745656036042 : Int) * 549755813888 = (372828018021 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK)) = q11EdgeS001G008082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G008082E2LogUp_exact : rup (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK) = q11EdgeS001G008082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G008082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G008082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G008082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G008082E2LogArgument = N3.frac (265644573656644564846790360400766329276401) (1566831265209650953128772956302310025000000) := rfl
  have hInt18 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (265644573656644564846790360400766329276401 : Int) * 4 * (391707816302412738282193239075577506250000 : Int) = (265644573656644564846790360400766329276401 : Int) * 1566831265209650953128772956302310025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK) = N3.frac (265644573656644564846790360400766329276401) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (391707816302412738282193239075577506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((745656036043 : Int)-1) * 391707816302412738282193239075577506250000 < (265644573656644564846790360400766329276401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353806064850662170324734658193587470414175 rfl
  have hInt26 : (265644573656644564846790360400766329276401 : Int) * 1099511627776 ≤ (745656036043 : Int) * 391707816302412738282193239075577506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37901751451750567957458580881990035835824 rfl
  have hBridge27 : (rup (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK)) = N3.frac (745656036043) 1099511627776 := root129_rup_cert (745656036043 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G008082E2LogUp = N3.frac (745656036043) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (745656036043 : Int) * 1099511627776 = (745656036043 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G008082E2LogArgument / pow2z q11EdgeS001G008082E2LogK)) = q11EdgeS001G008082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G008082E2LogY_exact : logCoordinate q11EdgeS001G008082E2LogDown = q11EdgeS001G008082E2LogY := by
  have hBridge1 : q11EdgeS001G008082E2LogDown = N3.frac (372828018021) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((372828018021 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176927795867 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082E2LogDown - (1 : Rat)) = N3.frac (-176927795867) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((372828018021 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (922583831909 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082E2LogDown + (1 : Rat)) = N3.frac (922583831909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-176927795867 : Int) * 549755813888 * (922583831909 : Int) = (-176927795867 : Int) * 549755813888 * (922583831909 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082E2LogDown - (1 : Rat)) / (q11EdgeS001G008082E2LogDown + (1 : Rat))) = N3.frac (-176927795867) (922583831909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082E2LogDown = ((q11EdgeS001G008082E2LogDown - (1 : Rat)) / (q11EdgeS001G008082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082E2LogDown = N3.frac (-176927795867) (922583831909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt23 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-176927795867 : Int) * 922583831909 = (-176927795867 : Int) * 922583831909 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082E2LogDown = q11EdgeS001G008082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082E2LogH0 : Rat := ((1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908 : Rat) / 1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465)
def q11EdgeS001G008082E2LogH1 : Rat := ((619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587 : Rat) / 1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265)
def q11EdgeS001G008082E2LogH2 : Rat := ((438891472124489914571621879544092863651154514720252623543850679254442465888 : Rat) / 2136674049692113912674717642731052058781357845568429550894737443958335042065)
def q11EdgeS001G008082E2LogH3 : Rat := ((73836360211441444611157266629082025179610325907455 : Rat) / 502061121972393041942167628492519712983525466863973)
def q11EdgeS001G008082E2LogH4 : Rat := ((9644501200452027032962292 : Rat) / 84264931763089502691843819)
def q11EdgeS001G008082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082E2LogP1 : Rat := ((31303444950354822281689 : Rat) / 851160926899893966584281)
def q11EdgeS001G008082E2LogP2 : Rat := ((979905665759894822023895907892682988064692721 : Rat) / 724474923481086640609188497103203049038276286961)
def q11EdgeS001G008082E2LogP3 : Rat := ((30674423064655659843179977620028047739604127592062277575605889885769 : Rat) / 616644747385891461089384601076782700947000821231870000258221484547860041)
def q11EdgeS001G008082E2LogP4 : Rat := ((960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841 : Rat) / 524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521)
def q11EdgeS001G008082E2LogP5 : Rat := ((30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449 : Rat) / 446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401)
def q11EdgeS001G008082E2LogP6 : Rat := ((940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361 : Rat) / 380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681)
theorem q11EdgeS001G008082E2LogH6_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 6 0 = q11EdgeS001G008082E2LogH6 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082E2LogH5_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 5 1 = q11EdgeS001G008082E2LogH5 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31303444950354822281689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 851160926899893966584281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH6)) = q11EdgeS001G008082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 5 0 q11EdgeS001G008082E2LogH6 q11EdgeS001G008082E2LogH5 q11EdgeS001G008082E2LogH6_exact hBridge32
theorem q11EdgeS001G008082E2LogH4_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 4 2 = q11EdgeS001G008082E2LogH4 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH4 = N3.frac (9644501200452027032962292) (84264931763089502691843819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9362770195898833632427091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31303444950354822281689 : Int) * (1 : Int) * (9362770195898833632427091 : Int) = (31303444950354822281689 : Int) * 851160926899893966584281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH5) = N3.frac (31303444950354822281689) (9362770195898833632427091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9362770195898833632427091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84264931763089502691843819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9362770195898833632427091 + (31303444950354822281689 : Int) * 9) * (84264931763089502691843819 : Int) = (9644501200452027032962292 : Int) * 9 * 9362770195898833632427091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH5)) = N3.frac (9644501200452027032962292) (84264931763089502691843819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84264931763089502691843819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84264931763089502691843819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9644501200452027032962292 : Int) * 84264931763089502691843819 = (9644501200452027032962292 : Int) * 84264931763089502691843819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH5)) = q11EdgeS001G008082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 4 1 q11EdgeS001G008082E2LogH5 q11EdgeS001G008082E2LogH4 q11EdgeS001G008082E2LogH5_exact hBridge32
theorem q11EdgeS001G008082E2LogH3_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 3 3 = q11EdgeS001G008082E2LogH3 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH3 = N3.frac (73836360211441444611157266629082025179610325907455) (502061121972393041942167628492519712983525466863973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E2LogH4 = N3.frac (9644501200452027032962292) (84264931763089502691843819) := rfl
  have hInt19 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84264931763089502691843819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71723017424627577420309661213217101854789352409139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31303444950354822281689 : Int) * (9644501200452027032962292 : Int) * (71723017424627577420309661213217101854789352409139 : Int) = (301906112401981027263943630837846189260139071188 : Int) * 851160926899893966584281 * 84264931763089502691843819 := rfl
  have hBridge23 : ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH4) = N3.frac (301906112401981027263943630837846189260139071188) (71723017424627577420309661213217101854789352409139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71723017424627577420309661213217101854789352409139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502061121972393041942167628492519712983525466863973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71723017424627577420309661213217101854789352409139 + (301906112401981027263943630837846189260139071188 : Int) * 7) * (502061121972393041942167628492519712983525466863973 : Int) = (73836360211441444611157266629082025179610325907455 : Int) * 7 * 71723017424627577420309661213217101854789352409139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH4)) = N3.frac (73836360211441444611157266629082025179610325907455) (502061121972393041942167628492519712983525466863973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502061121972393041942167628492519712983525466863973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502061121972393041942167628492519712983525466863973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73836360211441444611157266629082025179610325907455 : Int) * 502061121972393041942167628492519712983525466863973 = (73836360211441444611157266629082025179610325907455 : Int) * 502061121972393041942167628492519712983525466863973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH4)) = q11EdgeS001G008082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 3 2 q11EdgeS001G008082E2LogH4 q11EdgeS001G008082E2LogH3 q11EdgeS001G008082E2LogH4_exact hBridge32
theorem q11EdgeS001G008082E2LogH2_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 2 4 = q11EdgeS001G008082E2LogH2 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH2 = N3.frac (438891472124489914571621879544092863651154514720252623543850679254442465888) (2136674049692113912674717642731052058781357845568429550894737443958335042065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E2LogH3 = N3.frac (73836360211441444611157266629082025179610325907455) (502061121972393041942167628492519712983525466863973) := rfl
  have hInt19 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502061121972393041942167628492519712983525466863973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (427334809938422782534943528546210411756271569113685910178947488791667008413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31303444950354822281689 : Int) * (73836360211441444611157266629082025179610325907455 : Int) * (427334809938422782534943528546210411756271569113685910178947488791667008413 : Int) = (2311332437213426407335670199576490378976589121313342672980638092555091495 : Int) * 851160926899893966584281 * 502061121972393041942167628492519712983525466863973 := rfl
  have hBridge23 : ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH3) = N3.frac (2311332437213426407335670199576490378976589121313342672980638092555091495) (427334809938422782534943528546210411756271569113685910178947488791667008413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (427334809938422782534943528546210411756271569113685910178947488791667008413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2136674049692113912674717642731052058781357845568429550894737443958335042065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 427334809938422782534943528546210411756271569113685910178947488791667008413 + (2311332437213426407335670199576490378976589121313342672980638092555091495 : Int) * 5) * (2136674049692113912674717642731052058781357845568429550894737443958335042065 : Int) = (438891472124489914571621879544092863651154514720252623543850679254442465888 : Int) * 5 * 427334809938422782534943528546210411756271569113685910178947488791667008413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH3)) = N3.frac (438891472124489914571621879544092863651154514720252623543850679254442465888) (2136674049692113912674717642731052058781357845568429550894737443958335042065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2136674049692113912674717642731052058781357845568429550894737443958335042065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2136674049692113912674717642731052058781357845568429550894737443958335042065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438891472124489914571621879544092863651154514720252623543850679254442465888 : Int) * 2136674049692113912674717642731052058781357845568429550894737443958335042065 = (438891472124489914571621879544092863651154514720252623543850679254442465888 : Int) * 2136674049692113912674717642731052058781357845568429550894737443958335042065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH3)) = q11EdgeS001G008082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 2 3 q11EdgeS001G008082E2LogH3 q11EdgeS001G008082E2LogH2 q11EdgeS001G008082E2LogH3_exact hBridge32
theorem q11EdgeS001G008082E2LogH1_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 1 5 = q11EdgeS001G008082E2LogH1 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH1 = N3.frac (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587) (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E2LogH2 = N3.frac (438891472124489914571621879544092863651154514720252623543850679254442465888) (2136674049692113912674717642731052058781357845568429550894737443958335042065) := rfl
  have hInt19 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2136674049692113912674717642731052058781357845568429550894737443958335042065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31303444950354822281689 : Int) * (438891472124489914571621879544092863651154514720252623543850679254442465888 : Int) * (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) = (13738815036829158061176023990267613619300961100451797267450137222485864233025434638735955709524832 : Int) * 851160926899893966584281 * 2136674049692113912674717642731052058781357845568429550894737443958335042065 := rfl
  have hBridge23 : ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH2) = N3.frac (13738815036829158061176023990267613619300961100451797267450137222485864233025434638735955709524832) (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 + (13738815036829158061176023990267613619300961100451797267450137222485864233025434638735955709524832 : Int) * 3) * (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) = (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587 : Int) * 3 * 1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH2)) = N3.frac (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587) (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587 : Int) * 1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 = (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587 : Int) * 1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH2)) = q11EdgeS001G008082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 1 4 q11EdgeS001G008082E2LogH2 q11EdgeS001G008082E2LogH1 q11EdgeS001G008082E2LogH2_exact hBridge32
theorem q11EdgeS001G008082E2LogH0_exact : hsum (q11EdgeS001G008082E2LogY ^ 2) 0 6 = q11EdgeS001G008082E2LogH0 := by
  have hBridge1 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt2 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge6 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge8 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082E2LogH0 = N3.frac (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908) (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082E2LogH1 = N3.frac (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587) (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265) := rfl
  have hInt19 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31303444950354822281689 : Int) * (619956636576459084289453131925029872207788022071502650392766466435579621973355868120092501210451587 : Int) * (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) = (19406778444678317839320603346612195465349693538330919614256115822989361687426354180856593810439928214639867076473411090443 : Int) * 851160926899893966584281 * 1818653464618889778684831323804286775765461182913152559375948987639281273220991300444069636502780265 := rfl
  have hBridge23 : ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH1) = N3.frac (19406778444678317839320603346612195465349693538330919614256115822989361687426354180856593810439928214639867076473411090443) (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 + (19406778444678317839320603346612195465349693538330919614256115822989361687426354180856593810439928214639867076473411090443 : Int) * 1) * (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) = (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908 : Int) * 1 * 1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH1)) = N3.frac (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908) (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908 : Int) * 1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 = (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908 : Int) * 1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082E2LogY ^ 2) * q11EdgeS001G008082E2LogH1)) = q11EdgeS001G008082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 0 5 q11EdgeS001G008082E2LogH1 q11EdgeS001G008082E2LogH0 q11EdgeS001G008082E2LogH1_exact hBridge32
theorem q11EdgeS001G008082E2LogP0_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082E2LogP0 := by
  have hBridge1 : q11EdgeS001G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082E2LogP1_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082E2LogP1 := by
  have hBridge1 : q11EdgeS001G008082E2LogP1 = N3.frac (31303444950354822281689) (851160926899893966584281) := rfl
  have hBridge2 : q11EdgeS001G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt4 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge8 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge10 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31303444950354822281689 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 1 * 851160926899893966584281 := rfl
  have hBridge15 : (q11EdgeS001G008082E2LogP0 * (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31303444950354822281689 : Int) * 851160926899893966584281 = (31303444950354822281689 : Int) * 851160926899893966584281 := rfl
  have hBridge19 : (q11EdgeS001G008082E2LogP0 * (q11EdgeS001G008082E2LogY ^ 2)) = q11EdgeS001G008082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 0 q11EdgeS001G008082E2LogP0 q11EdgeS001G008082E2LogP1 q11EdgeS001G008082E2LogP0_exact hBridge19
theorem q11EdgeS001G008082E2LogP2_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082E2LogP2 := by
  have hBridge1 : q11EdgeS001G008082E2LogP2 = N3.frac (979905665759894822023895907892682988064692721) (724474923481086640609188497103203049038276286961) := rfl
  have hBridge2 : q11EdgeS001G008082E2LogP1 = N3.frac (31303444950354822281689) (851160926899893966584281) := rfl
  have hBridge3 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt4 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge8 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge10 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge9.trans hBridge8
  have hInt11 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724474923481086640609188497103203049038276286961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31303444950354822281689 : Int) * (31303444950354822281689 : Int) * (724474923481086640609188497103203049038276286961 : Int) = (979905665759894822023895907892682988064692721 : Int) * 851160926899893966584281 * 851160926899893966584281 := rfl
  have hBridge15 : (q11EdgeS001G008082E2LogP1 * (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (979905665759894822023895907892682988064692721) (724474923481086640609188497103203049038276286961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724474923481086640609188497103203049038276286961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724474923481086640609188497103203049038276286961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (979905665759894822023895907892682988064692721 : Int) * 724474923481086640609188497103203049038276286961 = (979905665759894822023895907892682988064692721 : Int) * 724474923481086640609188497103203049038276286961 := rfl
  have hBridge19 : (q11EdgeS001G008082E2LogP1 * (q11EdgeS001G008082E2LogY ^ 2)) = q11EdgeS001G008082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 1 q11EdgeS001G008082E2LogP1 q11EdgeS001G008082E2LogP2 q11EdgeS001G008082E2LogP1_exact hBridge19
theorem q11EdgeS001G008082E2LogP3_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082E2LogP3 := by
  have hBridge1 : q11EdgeS001G008082E2LogP3 = N3.frac (30674423064655659843179977620028047739604127592062277575605889885769) (616644747385891461089384601076782700947000821231870000258221484547860041) := rfl
  have hBridge2 : q11EdgeS001G008082E2LogP2 = N3.frac (979905665759894822023895907892682988064692721) (724474923481086640609188497103203049038276286961) := rfl
  have hBridge3 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt4 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge8 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge10 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge9.trans hBridge8
  have hInt11 : (724474923481086640609188497103203049038276286961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (616644747385891461089384601076782700947000821231870000258221484547860041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (979905665759894822023895907892682988064692721 : Int) * (31303444950354822281689 : Int) * (616644747385891461089384601076782700947000821231870000258221484547860041 : Int) = (30674423064655659843179977620028047739604127592062277575605889885769 : Int) * 724474923481086640609188497103203049038276286961 * 851160926899893966584281 := rfl
  have hBridge15 : (q11EdgeS001G008082E2LogP2 * (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (30674423064655659843179977620028047739604127592062277575605889885769) (616644747385891461089384601076782700947000821231870000258221484547860041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616644747385891461089384601076782700947000821231870000258221484547860041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (616644747385891461089384601076782700947000821231870000258221484547860041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30674423064655659843179977620028047739604127592062277575605889885769 : Int) * 616644747385891461089384601076782700947000821231870000258221484547860041 = (30674423064655659843179977620028047739604127592062277575605889885769 : Int) * 616644747385891461089384601076782700947000821231870000258221484547860041 := rfl
  have hBridge19 : (q11EdgeS001G008082E2LogP2 * (q11EdgeS001G008082E2LogY ^ 2)) = q11EdgeS001G008082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 2 q11EdgeS001G008082E2LogP2 q11EdgeS001G008082E2LogP3 q11EdgeS001G008082E2LogP2_exact hBridge19
theorem q11EdgeS001G008082E2LogP4_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082E2LogP4 := by
  have hBridge1 : q11EdgeS001G008082E2LogP4 = N3.frac (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841) (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521) := rfl
  have hBridge2 : q11EdgeS001G008082E2LogP3 = N3.frac (30674423064655659843179977620028047739604127592062277575605889885769) (616644747385891461089384601076782700947000821231870000258221484547860041) := rfl
  have hBridge3 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt4 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge8 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge10 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge9.trans hBridge8
  have hInt11 : (616644747385891461089384601076782700947000821231870000258221484547860041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30674423064655659843179977620028047739604127592062277575605889885769 : Int) * (31303444950354822281689 : Int) * (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 : Int) = (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841 : Int) * 616644747385891461089384601076782700947000821231870000258221484547860041 * 851160926899893966584281 := rfl
  have hBridge15 : (q11EdgeS001G008082E2LogP3 * (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841) (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841 : Int) * 524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 = (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841 : Int) * 524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 := rfl
  have hBridge19 : (q11EdgeS001G008082E2LogP3 * (q11EdgeS001G008082E2LogY ^ 2)) = q11EdgeS001G008082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 3 q11EdgeS001G008082E2LogP3 q11EdgeS001G008082E2LogP4 q11EdgeS001G008082E2LogP3_exact hBridge19
theorem q11EdgeS001G008082E2LogP5_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082E2LogP5 := by
  have hBridge1 : q11EdgeS001G008082E2LogP5 = N3.frac (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449) (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401) := rfl
  have hBridge2 : q11EdgeS001G008082E2LogP4 = N3.frac (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841) (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521) := rfl
  have hBridge3 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt4 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge8 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge10 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge9.trans hBridge8
  have hInt11 : (524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (960215113788342707388204871567444981457288050634040118541416255669294220972445844150383841 : Int) * (31303444950354822281689 : Int) * (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 : Int) = (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449 : Int) * 524863914752926343054785374835291998777910875299611128247027124859821435273013362321520818615521 * 851160926899893966584281 := rfl
  have hBridge15 : (q11EdgeS001G008082E2LogP4 * (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449) (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449 : Int) * 446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 = (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449 : Int) * 446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 := rfl
  have hBridge19 : (q11EdgeS001G008082E2LogP4 * (q11EdgeS001G008082E2LogY ^ 2)) = q11EdgeS001G008082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 4 q11EdgeS001G008082E2LogP4 q11EdgeS001G008082E2LogP5 q11EdgeS001G008082E2LogP4_exact hBridge19
theorem q11EdgeS001G008082E2LogP6_exact : (q11EdgeS001G008082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082E2LogP6 := by
  have hBridge1 : q11EdgeS001G008082E2LogP6 = N3.frac (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361) (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681) := rfl
  have hBridge2 : q11EdgeS001G008082E2LogP5 = N3.frac (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449) (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401) := rfl
  have hBridge3 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hInt4 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge8 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge10 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge9.trans hBridge8
  have hInt11 : (446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30058040954972077610047272000478700719617333299488134689276783132372106402046187906519525078933477838108775787449 : Int) * (31303444950354822281689 : Int) * (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 : Int) = (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361 : Int) * 446743656177407717528269598309266158045918056107948150464499404929687189764610277263824785114324749298514327267781225401 * 851160926899893966584281 := rfl
  have hBridge15 : (q11EdgeS001G008082E2LogP5 * (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361) (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361 : Int) * 380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 = (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361 : Int) * 380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 := rfl
  have hBridge19 : (q11EdgeS001G008082E2LogP5 * (q11EdgeS001G008082E2LogY ^ 2)) = q11EdgeS001G008082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2LogY ^ 2) 5 q11EdgeS001G008082E2LogP5 q11EdgeS001G008082E2LogP6 q11EdgeS001G008082E2LogP5_exact hBridge19
def q11EdgeS001G008082E2LogPositive : QI := ⟨((-1951249774011 : Rat) / 1099511627776), ((-975624885921 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082E2LogPositive_exact : logPos q11EdgeS001G008082E2LogArgument q11EdgeS001G008082E2LogK = q11EdgeS001G008082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082E2LogArgument q11EdgeS001G008082E2LogK q11EdgeS001G008082E2LogDown q11EdgeS001G008082E2LogUp q11EdgeS001G008082E2LogY q11EdgeS001G008082E2LogH0 q11EdgeS001G008082E2LogP6 q11EdgeS001G008082E2LogPositive
    q11EdgeS001G008082E2LogDown_exact q11EdgeS001G008082E2LogUp_exact q11EdgeS001G008082E2LogY_exact q11EdgeS001G008082E2LogH0_exact q11EdgeS001G008082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E2LogDown = N3.frac (372828018021) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082E2LogUp = N3.frac (745656036043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082E2LogY = N3.frac (-176927795867) (922583831909) := rfl
  have hBridge7 : q11EdgeS001G008082E2LogH0 = N3.frac (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908) (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465) := rfl
  have hBridge8 : q11EdgeS001G008082E2LogP6 = N3.frac (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361) (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (372828018021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372828018020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (922583831909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922583831908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-176927795867 : Int) * 1 < (0 : Int) * 922583831909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176927795866 rfl
  have hBridge16 : q11EdgeS001G008082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082E2LogY) = N3.frac (176927795867) (922583831909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176927795867) (922583831909))
  have hInt18 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-176927795867 : Int) * (1567373547099396059074774761488219433094455757952371260973746553904355474221800964900009474231575184533992011059335357104908 : Int) * (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) = (-277311946988537655898966021889591300983838332472459904370160413935384517185318781798932508323210130935092994055314892486552710727815236 : Int) * 922583831909 * 1547966768654717741235454158141607237629106064414040341359490438081366112534374610719152880421135256319352143982861946014465 := rfl
  have hBridge22 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0) = N3.frac (-277311946988537655898966021889591300983838332472459904370160413935384517185318781798932508323210130935092994055314892486552710727815236) (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-277311946988537655898966021889591300983838332472459904370160413935384517185318781798932508323210130935092994055314892486552710727815236 : Int) * (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) = (-554623893977075311797932043779182601967676664944919808740320827870769034370637563597865016646420261870185988110629784973105421455630472 : Int) * 1 * 1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) = N3.frac (-554623893977075311797932043779182601967676664944919808740320827870769034370637563597865016646420261870185988110629784973105421455630472) (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350813188927325940231890978284885026446858814843739628669898527609572364640657669190059539040549431913795439462724131910618688963291034134040705984330119029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176927795867 : Int) * (940920230349479122927986947051543144666426434095909475868239114823530534904277709801642812179894224344418909407468543214027171868721361 : Int) * (350813188927325940231890978284885026446858814843739628669898527609572364640657669190059539040549431913795439462724131910618688963291034134040705984330119029 : Int) = (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * 922583831909 * 380250744478609893934760043175077222007713269840221453420569676611072678338747738773386160173818841093253576551090272495440721922792312524521681 := rfl
  have hBridge32 : ((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) = N3.frac (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987) (350813188927325940231890978284885026446858814843739628669898527609572364640657669190059539040549431913795439462724131910618688963291034134040705984330119029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (922583831909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-176927795867 : Int) * (-176927795867 : Int) * (851160926899893966584281 : Int) = (31303444950354822281689 : Int) * 922583831909 * 922583831909 := rfl
  have hBridge37 : (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) = N3.frac (31303444950354822281689) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082E2LogY ^ 2) = (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogY) := pow_two q11EdgeS001G008082E2LogY
  have hBridge39 : (q11EdgeS001G008082E2LogY ^ 2) = N3.frac (31303444950354822281689) (851160926899893966584281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 851160926899893966584281 - (31303444950354822281689 : Int) * 1) * (851160926899893966584281 : Int) = (819857481949539144302592 : Int) * 1 * 851160926899893966584281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2)) = N3.frac (819857481949539144302592) (851160926899893966584281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (350813188927325940231890978284885026446858814843739628669898527609572364640657669190059539040549431913795439462724131910618688963291034134040705984330119029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (851160926899893966584281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (337911208819471976784267226888008957791819570542905200842750441053604812859628365210805214008181287928325584540453319826059321417209070290466316087961059328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (819857481949539144302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * 851160926899893966584281 * (337911208819471976784267226888008957791819570542905200842750441053604812859628365210805214008181287928325584540453319826059321417209070290466316087961059328 : Int) = (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * 350813188927325940231890978284885026446858814843739628669898527609572364640657669190059539040549431913795439462724131910618688963291034134040705984330119029 * (819857481949539144302592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))) = N3.frac (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987) (337911208819471976784267226888008957791819570542905200842750441053604812859628365210805214008181287928325584540453319826059321417209070290466316087961059328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (337911208819471976784267226888008957791819570542905200842750441053604812859628365210805214008181287928325584540453319826059321417209070290466316087961059328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * (168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 : Int) = (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * 1 * 337911208819471976784267226888008957791819570542905200842750441053604812859628365210805214008181287928325584540453319826059321417209070290466316087961059328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2)))) = N3.frac (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987) (168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G008082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G008082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G008082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G008082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((745656036043 : Int) * 549755813888 - (372828018021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G008082E2LogUp - q11EdgeS001G008082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (745656036042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (372828018021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (745656036042 : Int) = (1 : Int) * 1099511627776 * (372828018021 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082E2LogUp - q11EdgeS001G008082E2LogDown) / q11EdgeS001G008082E2LogDown) = N3.frac (1) (745656036042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-554623893977075311797932043779182601967676664944919808740320827870769034370637563597865016646420261870185988110629784973105421455630472 : Int) * 168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 - (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * 1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685) * (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) = (-75785425049794080950093390171919979507774980600640847583478072316760493464167597880058167278217048727884337739033661060692622094988671500811352194963213273889 : Int) * 1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 * 168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) = N3.frac (-75785425049794080950093390171919979507774980600640847583478072316760493464167597880058167278217048727884337739033661060692622094988671500811352194963213273889) (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-75785425049794080950093390171919979507774980600640847583478072316760493464167597880058167278217048727884337739033661060692622094988671500811352194963213273889 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920) * (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 : Int) = (-33026892469587430542233483753195016092775316139005438392470841732874000294379502230970338669038202479898359449752499795255931058739668774761431144472274157137508122942502737 : Int) * 195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogK : Rat) * L2.hi)) = N3.frac (-33026892469587430542233483753195016092775316139005438392470841732874000294379502230970338669038202479898359449752499795255931058739668774761431144472274157137508122942502737) (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-554623893977075311797932043779182601967676664944919808740320827870769034370637563597865016646420261870185988110629784973105421455630472 : Int) * 168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 + (166474942442403260331181073909175963026884745940093800446126772696242384207785365024863324534612146606461650704379360338995267555380457881310414987 : Int) * 1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685) * (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) = (-75785424665236963908141858806891698777578506008537084461861393286207648535847690360073974070782769052930279078107247933576299711909603447882494489136154653919 : Int) * 1428129113093262002639810397026191675539909009017295520872349106868751846031502243840156250637325826447086808428063471378561810042563685 * 168955604409735988392133613444004478895909785271452600421375220526802406429814182605402607004090643964162792270226659913029660708604535145233158043980529664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) = N3.frac (-75785424665236963908141858806891698777578506008537084461861393286207648535847690360073974070782769052930279078107247933576299711909603447882494489136154653919) (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745656036042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-75785424665236963908141858806891698777578506008537084461861393286207648535847690360073974070782769052930279078107247933576299711909603447882494489136154653919 : Int) * 745656036042 + (1 : Int) * 195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920) * (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) = (-75785424664975256480506614190388340854469459868723906762168804342825716810847323505970723744466221274881541218630494452331646921373788834137539805613072168159 : Int) * 195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 * 745656036042 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogUp - q11EdgeS001G008082E2LogDown) / q11EdgeS001G008082E2LogDown)) = N3.frac (-75785424664975256480506614190388340854469459868723906762168804342825716810847323505970723744466221274881541218630494452331646921373788834137539805613072168159) (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-75785424664975256480506614190388340854469459868723906762168804342825716810847323505970723744466221274881541218630494452331646921373788834137539805613072168159 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920) * (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 : Int) = (-33026892432888247605567275159090427699898562391163356257503150351618675724649349039069669848408729917602324012875953317373718303177925396019889195620973194506712778105161903 : Int) * 195143723093245066592914323527825173124775801988527753486688379708456779426435380909240011089724693778608025072111792199549258118438238092744297540797511761920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogUp - q11EdgeS001G008082E2LogDown) / q11EdgeS001G008082E2LogDown)) + ((q11EdgeS001G008082E2LogK : Rat) * L2.lo)) = N3.frac (-33026892432888247605567275159090427699898562391163356257503150351618675724649349039069669848408729917602324012875953317373718303177925396019889195620973194506712778105161903) (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1951249774011 : Int) * 18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 ≤ (-33026892469587430542233483753195016092775316139005438392470841732874000294379502230970338669038202479898359449752499795255931058739668774761431144472274157137508122942502737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10180764115146781633175156064344942365596006893110997633280521848340791011751719581564001454223929851180019035701467144393670799636287733071869672035747079066484785794777088 rfl
  have hInt115 : (-33026892469587430542233483753195016092775316139005438392470841732874000294379502230970338669038202479898359449752499795255931058739668774761431144472274157137508122942502737 : Int) * 1099511627776 < ((-1951249774011 : Int)+1) * 18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8429591557045321427825126559692339922457105326559083837846833699417004267411200503316828460796506796102393023330190284304798182911304248123990002494044920933515214205222911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogK : Rat) * L2.hi))) = N3.frac (-1951249774011) 1099511627776 := root129_rdn_cert (-1951249774011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1951249771842 : Int)-1) * 18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 < (-33026892432888247605567275159090427699898562391163356257503150351618675724649349039069669848408729917602324012875953317373718303177925396019889195620973194506712778105161903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14108035545734271462858888193912258507005090259790048002021426240648178883087449833326291620360765734421590108659489790555776268959735074129350088908227986694343124448182271 rfl
  have hInt119 : (-33026892432888247605567275159090427699898562391163356257503150351618675724649349039069669848408729917602324012875953317373718303177925396019889195620973194506712778105161903 : Int) * 1099511627776 ≤ (-1951249771842 : Int) * 18610355672192103061000282624037282288053112219670081471127355547757795279162920084880829915020436647282412059031657428698468982547591981195859674529792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4502320126457831598141394430125023781048021959880033469105929307109616396075470251554538294659670912860821950372167638142692713587856907066509585621564013305656875551817728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogUp - q11EdgeS001G008082E2LogDown) / q11EdgeS001G008082E2LogDown)) + ((q11EdgeS001G008082E2LogK : Rat) * L2.lo))) = N3.frac (-1951249771842) 1099511627776 := root129_rup_cert (-1951249771842 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082E2LogPositive.lo = N3.frac (-1951249774011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082E2LogPositive.hi = N3.frac (-975624885921) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1951249774011 : Int) * 1099511627776 = (-1951249774011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogK : Rat) * L2.hi))) = q11EdgeS001G008082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1951249771842 : Int) * 549755813888 = (-975624885921 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082E2LogY * q11EdgeS001G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082E2LogY) * q11EdgeS001G008082E2LogP6) / ((1 : Rat) - (q11EdgeS001G008082E2LogY ^ 2))))) + ((q11EdgeS001G008082E2LogUp - q11EdgeS001G008082E2LogDown) / q11EdgeS001G008082E2LogDown)) + ((q11EdgeS001G008082E2LogK : Rat) * L2.lo))) = q11EdgeS001G008082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082E2LogValue : QI := ⟨((-1951249774011 : Rat) / 1099511627776), ((-975624885921 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082E2LogValue_exact : logI q11EdgeS001G008082E2LogArgument = q11EdgeS001G008082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082E2LogArgument q11EdgeS001G008082E2LogK q11EdgeS001G008082E2LogPositive q11EdgeS001G008082E2LogValue q11EdgeS001G008082E2LogK_exact q11EdgeS001G008082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E2LogArgument = N3.frac (265644573656644564846790360400766329276401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (265644573656644564846790360400766329276401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265644573656644564846790360400766329276400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082E2LogPositive.lo = N3.frac (-1951249774011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082E2LogPositive.hi = N3.frac (-975624885921) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G008082E2LogValue.lo = N3.frac (-1951249774011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082E2LogValue.hi = N3.frac (-975624885921) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1951249774011 : Int) * 1099511627776 = (-1951249774011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082E2LogPositive.lo = q11EdgeS001G008082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-975624885921 : Int) * 549755813888 = (-975624885921 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G008082E2LogPositive.hi = q11EdgeS001G008082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082E2AtanMagnitude : Rat := ((504277343443195513049 : Rat) / 106531378225000000000)
def q11EdgeS001G008082E2AtanReduced : Rat := ((106531378225000000000 : Rat) / 504277343443195513049)
def q11EdgeS001G008082E2AtanRatio : Rat := ((-78151830543195513049 : Rat) / 2123640751997782052196)
def q11EdgeS001G008082E2AtanDown : Rat := ((-40462986187 : Rat) / 1099511627776)
def q11EdgeS001G008082E2AtanUp : Rat := ((-20231493093 : Rat) / 549755813888)
def q11EdgeS001G008082E2AtanIndex : Nat := 1
theorem q11EdgeS001G008082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082E2AtanArgument = q11EdgeS001G008082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082E2AtanArgument = N3.frac (504277343443195513049) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (504277343443195513049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504277343443195513049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082E2AtanMagnitude = N3.frac (504277343443195513049) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (504277343443195513049 : Int) * 106531378225000000000 = (504277343443195513049 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082E2AtanArgument = q11EdgeS001G008082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082E2AtanMagnitude = q11EdgeS001G008082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G008082E2AtanMagnitude = N3.frac (504277343443195513049) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (504277343443195513049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397745965218195513048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (504277343443195513049 : Int) = (106531378225000000000 : Int) * 1 * (504277343443195513049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082E2AtanMagnitude) = N3.frac (106531378225000000000) (504277343443195513049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082E2AtanReduced = N3.frac (106531378225000000000) (504277343443195513049) := rfl
  have hInt14 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 504277343443195513049 = (106531378225000000000 : Int) * 504277343443195513049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082E2AtanMagnitude) = q11EdgeS001G008082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082E2AtanIndex_exact : atIdx q11EdgeS001G008082E2AtanReduced = q11EdgeS001G008082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G008082E2AtanReduced = N3.frac (106531378225000000000) (504277343443195513049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (504277343443195513049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504277343443195513048 rfl
  have hInt12 : (1 : Int) * 504277343443195513049 ≤ (106531378225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347973682356804486951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G008082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (504277343443195513049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504277343443195513048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (106531378225000000000 : Int) * 8 < (3 : Int) * 504277343443195513049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660581004529586539146 rfl
  have hBridge25 : q11EdgeS001G008082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G008082E2AtanIndex]
theorem q11EdgeS001G008082E2AtanRatio_exact : (q11EdgeS001G008082E2AtanReduced - (q11EdgeS001G008082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082E2AtanReduced * ((q11EdgeS001G008082E2AtanIndex : Rat) / 4)) = q11EdgeS001G008082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G008082E2AtanReduced = N3.frac (106531378225000000000) (504277343443195513049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G008082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G008082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G008082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2017109373772782052196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 4 - (1 : Int) * 504277343443195513049) * (2017109373772782052196 : Int) = (-78151830543195513049 : Int) * 504277343443195513049 * 4 := rfl
  have hBridge16 : (q11EdgeS001G008082E2AtanReduced - ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-78151830543195513049) (2017109373772782052196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (1 : Int) * (504277343443195513049 : Int) = (26632844556250000000 : Int) * 504277343443195513049 * 4 := rfl
  have hBridge22 : (q11EdgeS001G008082E2AtanReduced * ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (26632844556250000000) (504277343443195513049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 504277343443195513049 + (26632844556250000000 : Int) * 1) * (504277343443195513049 : Int) = (530910187999445513049 : Int) * 1 * 504277343443195513049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082E2AtanReduced * ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (530910187999445513049) (504277343443195513049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2017109373772782052196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (504277343443195513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2123640751997782052196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (530910187999445513049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-78151830543195513049 : Int) * 504277343443195513049 * (2123640751997782052196 : Int) = (-78151830543195513049 : Int) * 2017109373772782052196 * (530910187999445513049 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082E2AtanReduced - ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082E2AtanReduced * ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-78151830543195513049) (2123640751997782052196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082E2AtanRatio = N3.frac (-78151830543195513049) (2123640751997782052196) := rfl
  have hInt35 : (2123640751997782052196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2123640751997782052196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-78151830543195513049 : Int) * 2123640751997782052196 = (-78151830543195513049 : Int) * 2123640751997782052196 := rfl
  have hBridge38 : ((q11EdgeS001G008082E2AtanReduced - ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082E2AtanReduced * ((q11EdgeS001G008082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082E2AtanDown_exact : rdn q11EdgeS001G008082E2AtanRatio = q11EdgeS001G008082E2AtanDown := by
  have hBridge1 : q11EdgeS001G008082E2AtanRatio = N3.frac (-78151830543195513049) (2123640751997782052196) := rfl
  have hInt2 : 0 < (2123640751997782052196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-40462986187 : Int) * 2123640751997782052196 ≤ (-78151830543195513049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13534999517822167628 rfl
  have hInt4 : (-78151830543195513049 : Int) * 1099511627776 < ((-40462986187 : Int)+1) * 2123640751997782052196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2110105752479959884567 rfl
  have hBridge5 : (rdn q11EdgeS001G008082E2AtanRatio) = N3.frac (-40462986187) 1099511627776 := root129_rdn_cert (-40462986187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-40462986187 : Int) * 1099511627776 = (-40462986187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082E2AtanRatio) = q11EdgeS001G008082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082E2AtanUp_exact : rup q11EdgeS001G008082E2AtanRatio = q11EdgeS001G008082E2AtanUp := by
  have hBridge1 : q11EdgeS001G008082E2AtanRatio = N3.frac (-78151830543195513049) (2123640751997782052196) := rfl
  have hInt2 : 0 < (2123640751997782052196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-40462986186 : Int)-1) * 2123640751997782052196 < (-78151830543195513049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13534999517822167627 rfl
  have hInt4 : (-78151830543195513049 : Int) * 1099511627776 ≤ (-40462986186 : Int) * 2123640751997782052196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2110105752479959884568 rfl
  have hBridge5 : (rup q11EdgeS001G008082E2AtanRatio) = N3.frac (-40462986186) 1099511627776 := root129_rup_cert (-40462986186 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082E2AtanUp = N3.frac (-20231493093) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-40462986186 : Int) * 549755813888 = (-20231493093 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082E2AtanRatio) = q11EdgeS001G008082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082E2AtanH0 : Rat := ((8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G008082E2AtanH1 : Rat := ((2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G008082E2AtanH2 : Rat := ((1223241802244913195896226183864122013629171339269519969345117206258060768013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082E2AtanH3 : Rat := ((144536423508345351959047521879043404361822205515279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082E2AtanH4 : Rat := ((13283448736500396746577215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082E2AtanP1 : Rat := ((1637253251169352798969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082E2AtanP2 : Rat := ((2680598208464615842384569766956634527462961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082E2AtanP3 : Rat := ((4388818131887434815925010084091228889438543785406450143826487209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082E2AtanP4 : Rat := ((7185606755223708053224844209304587632368775048531807687319376590008534683723226887521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082E2AtanP5 : Rat := ((11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082E2AtanP6 : Rat := ((19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082E2AtanH6_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 6 0 = q11EdgeS001G008082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082E2AtanH5_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 5 1 = q11EdgeS001G008082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1637253251169352798969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH6)) = q11EdgeS001G008082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E2AtanDown ^ 2) 5 0 q11EdgeS001G008082E2AtanH6 q11EdgeS001G008082E2AtanH5 q11EdgeS001G008082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2850007ba176bbd2 : q11EdgeS001G008082E2AtanH4 = N3.frac (13283448736500396746577215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanH4_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 4 2 = q11EdgeS001G008082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH4 = N3.frac (13283448736500396746577215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2850007ba176bbd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1637253251169352798969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1637253251169352798969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH5) = N3.frac (-1637253251169352798969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1637253251169352798969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283448736500396746577215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH5)) = N3.frac (13283448736500396746577215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283448736500396746577215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283448736500396746577215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH5)) = q11EdgeS001G008082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E2AtanDown ^ 2) 4 1 q11EdgeS001G008082E2AtanH5 q11EdgeS001G008082E2AtanH4 q11EdgeS001G008082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ccac613b0b118f1 : q11EdgeS001G008082E2AtanH3 = N3.frac (144536423508345351959047521879043404361822205515279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanH3_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 3 3 = q11EdgeS001G008082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH3 = N3.frac (144536423508345351959047521879043404361822205515279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ccac613b0b118f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E2AtanH4 = N3.frac (13283448736500396746577215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2850007ba176bbd2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1637253251169352798969 : Int) * (13283448736500396746577215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21748369630576706159610937124087797730730891335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH4) = N3.frac (-21748369630576706159610937124087797730730891335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21748369630576706159610937124087797730730891335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144536423508345351959047521879043404361822205515279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH4)) = N3.frac (144536423508345351959047521879043404361822205515279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144536423508345351959047521879043404361822205515279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144536423508345351959047521879043404361822205515279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH4)) = q11EdgeS001G008082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E2AtanDown ^ 2) 3 2 q11EdgeS001G008082E2AtanH4 q11EdgeS001G008082E2AtanH3 q11EdgeS001G008082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af600d66fc8e908b : q11EdgeS001G008082E2AtanH2 = N3.frac (1223241802244913195896226183864122013629171339269519969345117206258060768013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanH2_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 2 4 = q11EdgeS001G008082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH2 = N3.frac (1223241802244913195896226183864122013629171339269519969345117206258060768013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af600d66fc8e908b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E2AtanH3 = N3.frac (144536423508345351959047521879043404361822205515279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ccac613b0b118f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1637253251169352798969 : Int) * (144536423508345351959047521879043404361822205515279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-236642729301428900999796830144103567855000253056793726631178247544947351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH3) = N3.frac (-236642729301428900999796830144103567855000253056793726631178247544947351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-236642729301428900999796830144103567855000253056793726631178247544947351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223241802244913195896226183864122013629171339269519969345117206258060768013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH3)) = N3.frac (1223241802244913195896226183864122013629171339269519969345117206258060768013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223241802244913195896226183864122013629171339269519969345117206258060768013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223241802244913195896226183864122013629171339269519969345117206258060768013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH3)) = q11EdgeS001G008082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E2AtanDown ^ 2) 2 3 q11EdgeS001G008082E2AtanH3 q11EdgeS001G008082E2AtanH2 q11EdgeS001G008082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12dca225da50c609 : q11EdgeS001G008082E2AtanH1 = N3.frac (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanH1_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 1 5 = q11EdgeS001G008082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH1 = N3.frac (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12dca225da50c609
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E2AtanH2 = N3.frac (1223241802244913195896226183864122013629171339269519969345117206258060768013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af600d66fc8e908b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1637253251169352798969 : Int) * (1223241802244913195896226183864122013629171339269519969345117206258060768013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2002756617691742651219956215530326417776721770640874066953080997599682214198005334244091334578597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH2) = N3.frac (-2002756617691742651219956215530326417776721770640874066953080997599682214198005334244091334578597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2002756617691742651219956215530326417776721770640874066953080997599682214198005334244091334578597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH2)) = N3.frac (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH2)) = q11EdgeS001G008082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E2AtanDown ^ 2) 1 4 q11EdgeS001G008082E2AtanH2 q11EdgeS001G008082E2AtanH1 q11EdgeS001G008082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8cdad4b8da544252 : q11EdgeS001G008082E2AtanH0 = N3.frac (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanH0_exact : hsum (-q11EdgeS001G008082E2AtanDown ^ 2) 0 6 = q11EdgeS001G008082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge8 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (-1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082E2AtanH0 = N3.frac (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cdad4b8da544252
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082E2AtanH1 = N3.frac (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12dca225da50c609
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1637253251169352798969 : Int) * (2465062269870959402515030114410302365948347001551293075221879976037064101062441829942277119077166683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4035931215681132827292274044446457744508631832928912111452380604408538130611926894071576766094476213431800317064203549827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH1) = N3.frac (-4035931215681132827292274044446457744508631832928912111452380604408538130611926894071576766094476213431800317064203549827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4035931215681132827292274044446457744508631832928912111452380604408538130611926894071576766094476213431800317064203549827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH1)) = N3.frac (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082E2AtanDown ^ 2)) * q11EdgeS001G008082E2AtanH1)) = q11EdgeS001G008082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082E2AtanDown ^ 2) 0 5 q11EdgeS001G008082E2AtanH1 q11EdgeS001G008082E2AtanH0 q11EdgeS001G008082E2AtanH1_exact hBridge33
theorem q11EdgeS001G008082E2AtanP0_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd4df2cf28d91363 : q11EdgeS001G008082E2AtanP1 = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanP1_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP1 = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd4df2cf28d91363
  have hBridge2 : q11EdgeS001G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge10 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1637253251169352798969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E2AtanP0 * (q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1637253251169352798969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1637253251169352798969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E2AtanP0 * (q11EdgeS001G008082E2AtanDown ^ 2)) = q11EdgeS001G008082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2AtanDown ^ 2) 0 q11EdgeS001G008082E2AtanP0 q11EdgeS001G008082E2AtanP1 q11EdgeS001G008082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9595fa6f1a17401f : q11EdgeS001G008082E2AtanP2 = N3.frac (2680598208464615842384569766956634527462961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanP2_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP2 = N3.frac (2680598208464615842384569766956634527462961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9595fa6f1a17401f
  have hBridge2 : q11EdgeS001G008082E2AtanP1 = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd4df2cf28d91363
  have hBridge3 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge10 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1637253251169352798969 : Int) * (1637253251169352798969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2680598208464615842384569766956634527462961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E2AtanP1 * (q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (2680598208464615842384569766956634527462961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2680598208464615842384569766956634527462961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2680598208464615842384569766956634527462961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E2AtanP1 * (q11EdgeS001G008082E2AtanDown ^ 2)) = q11EdgeS001G008082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2AtanDown ^ 2) 1 q11EdgeS001G008082E2AtanP1 q11EdgeS001G008082E2AtanP2 q11EdgeS001G008082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c611c2c6d2dfdc2 : q11EdgeS001G008082E2AtanP3 = N3.frac (4388818131887434815925010084091228889438543785406450143826487209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanP3_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP3 = N3.frac (4388818131887434815925010084091228889438543785406450143826487209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c611c2c6d2dfdc2
  have hBridge2 : q11EdgeS001G008082E2AtanP2 = N3.frac (2680598208464615842384569766956634527462961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9595fa6f1a17401f
  have hBridge3 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge10 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2680598208464615842384569766956634527462961 : Int) * (1637253251169352798969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4388818131887434815925010084091228889438543785406450143826487209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E2AtanP2 * (q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (4388818131887434815925010084091228889438543785406450143826487209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4388818131887434815925010084091228889438543785406450143826487209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4388818131887434815925010084091228889438543785406450143826487209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E2AtanP2 * (q11EdgeS001G008082E2AtanDown ^ 2)) = q11EdgeS001G008082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2AtanDown ^ 2) 2 q11EdgeS001G008082E2AtanP2 q11EdgeS001G008082E2AtanP3 q11EdgeS001G008082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_255dc15badf92457 : q11EdgeS001G008082E2AtanP4 = N3.frac (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanP4_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP4 = N3.frac (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_255dc15badf92457
  have hBridge2 : q11EdgeS001G008082E2AtanP3 = N3.frac (4388818131887434815925010084091228889438543785406450143826487209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c611c2c6d2dfdc2
  have hBridge3 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge10 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4388818131887434815925010084091228889438543785406450143826487209 : Int) * (1637253251169352798969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E2AtanP3 * (q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E2AtanP3 * (q11EdgeS001G008082E2AtanDown ^ 2)) = q11EdgeS001G008082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2AtanDown ^ 2) 3 q11EdgeS001G008082E2AtanP3 q11EdgeS001G008082E2AtanP4 q11EdgeS001G008082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bed0bb06c3ba4764 : q11EdgeS001G008082E2AtanP5 = N3.frac (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanP5_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP5 = N3.frac (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bed0bb06c3ba4764
  have hBridge2 : q11EdgeS001G008082E2AtanP4 = N3.frac (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_255dc15badf92457
  have hBridge3 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge10 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7185606755223708053224844209304587632368775048531807687319376590008534683723226887521 : Int) * (1637253251169352798969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E2AtanP4 * (q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E2AtanP4 * (q11EdgeS001G008082E2AtanDown ^ 2)) = q11EdgeS001G008082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2AtanDown ^ 2) 4 q11EdgeS001G008082E2AtanP4 q11EdgeS001G008082E2AtanP5 q11EdgeS001G008082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fc55054cf590c816 : q11EdgeS001G008082E2AtanP6 = N3.frac (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanP6_exact : (q11EdgeS001G008082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G008082E2AtanP6 = N3.frac (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc55054cf590c816
  have hBridge2 : q11EdgeS001G008082E2AtanP5 = N3.frac (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bed0bb06c3ba4764
  have hBridge3 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-40462986187 : Int) * (-40462986187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1637253251169352798969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082E2AtanDown ^ 2) = (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanDown) := pow_two q11EdgeS001G008082E2AtanDown
  have hBridge10 : (q11EdgeS001G008082E2AtanDown ^ 2) = N3.frac (1637253251169352798969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11764658021614479858704946236212993943844873367690377751037231243157534722818230114091212220289319487765849 : Int) * (1637253251169352798969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082E2AtanP5 * (q11EdgeS001G008082E2AtanDown ^ 2)) = N3.frac (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082E2AtanP5 * (q11EdgeS001G008082E2AtanDown ^ 2)) = q11EdgeS001G008082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082E2AtanDown ^ 2) 5 q11EdgeS001G008082E2AtanP5 q11EdgeS001G008082E2AtanP6 q11EdgeS001G008082E2AtanP5_exact hBridge19
def q11EdgeS001G008082E2AtanSeries : QI := ⟨((-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191 : Rat) / (3465 * 2 ^ 520)), ((-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G008082E2AtanShifted : QI := ⟨((236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473 : Rat) / (330448150634765625 * 2 ^ 520)), ((236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS001G008082E2AtanPositive : QI := ⟨((1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS001G008082E2AtanValue : QI := ⟨((1498196672131 : Rat) / 1099511627776), ((1498196672133 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0144a9369329a727 : q11EdgeS001G008082E2AtanSeries.lo = N3.frac (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e2e7f7530f0c6aa : q11EdgeS001G008082E2AtanSeries.hi = N3.frac (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanSeries_exact : atser q11EdgeS001G008082E2AtanRatio = q11EdgeS001G008082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082E2AtanRatio q11EdgeS001G008082E2AtanDown q11EdgeS001G008082E2AtanUp q11EdgeS001G008082E2AtanH0 q11EdgeS001G008082E2AtanP6 q11EdgeS001G008082E2AtanSeries
    q11EdgeS001G008082E2AtanDown_exact q11EdgeS001G008082E2AtanUp_exact q11EdgeS001G008082E2AtanH0_exact q11EdgeS001G008082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E2AtanDown = N3.frac (-40462986187) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082E2AtanUp = N3.frac (-20231493093) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082E2AtanH0 = N3.frac (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cdad4b8da544252
  have hBridge7 : q11EdgeS001G008082E2AtanP6 = N3.frac (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc55054cf590c816
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-40462986187 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40462986186 rfl
  have hBridge11 : q11EdgeS001G008082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-40462986187 : Int) * (8943459896355457130330467656945989686807921940320330559846782289808935472157742812497649572349583109711972690568505860998013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-361879094250219313506632371548255835302353401593355773798354328628935186879093070507190925615947638503484056526994677830791142053446431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanH0) = N3.frac (-361879094250219313506632371548255835302353401593355773798354328628935186879093070507190925615947638503484056526994677830791142053446431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G008082E2AtanDown) = N3.frac (40462986187) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-40462986187) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (40462986187 : Int) * (19261724594783913182212204139350696547630662712171964648663506038005523784036355071073010979839687489194464268254522880640609681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (779386896216539651341659630193371457555608092900270162347523752826808605903163006346654646545752610349672319443247821919636439233561476347 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) = N3.frac (779386896216539651341659630193371457555608092900270162347523752826808605903163006346654646545752610349672319443247821919636439233561476347) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (779386896216539651341659630193371457555608092900270162347523752826808605903163006346654646545752610349672319443247821919636439233561476347 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59952838170503050103204586937951650581200622530790012488271057909754508146397154334358049734288662334590178418711370916895110710273959719 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) / (13 : Rat)) = N3.frac (59952838170503050103204586937951650581200622530790012488271057909754508146397154334358049734288662334590178418711370916895110710273959719) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-361879094250219313506632371548255835302353401593355773798354328628935186879093070507190925615947638503484056526994677830791142053446431 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (59952838170503050103204586937951650581200622530790012488271057909754508146397154334358049734288662334590178418711370916895110710273959719 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanH0) - (((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) / (13 : Rat))) = N3.frac (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-361879094250219313506632371548255835302353401593355773798354328628935186879093070507190925615947638503484056526994677830791142053446431 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (59952838170503050103204586937951650581200622530790012488271057909754508146397154334358049734288662334590178418711370916895110710273959719 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-437484980617846023345317494685765787088048011711707688761583349382146195106220081367730710736850386400501152429443562869067761243615433160923639658413310431521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanH0) + (((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) / (13 : Rat))) = N3.frac (-437484980617846023345317494685765787088048011711707688761583349382146195106220081367730710736850386400501152429443562869067761243615433160923639658413310431521) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20231493093 : Int) * 1099511627776 - (-40462986187 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G008082E2AtanUp - q11EdgeS001G008082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-437484980617846023345317494685765787088048011711707688761583349382146195106220081367730710736850386400501152429443562869067761243615433160923639658413310431521 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanH0) + (((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G008082E2AtanUp - q11EdgeS001G008082E2AtanDown)) = N3.frac (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G008082E2AtanSeries.lo = N3.frac (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0144a9369329a727
  have hBridge53 : q11EdgeS001G008082E2AtanSeries.hi = N3.frac (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e2e7f7530f0c6aa
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanH0) - (((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) / (13 : Rat))) = q11EdgeS001G008082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G008082E2AtanDown * q11EdgeS001G008082E2AtanH0) + (((-q11EdgeS001G008082E2AtanDown) * q11EdgeS001G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G008082E2AtanUp - q11EdgeS001G008082E2AtanDown)) = q11EdgeS001G008082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c3f66bdb6149e149 : q11EdgeS001G008082E2AtanShifted.lo = N3.frac (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bc06ee64f4e7a86 : q11EdgeS001G008082E2AtanShifted.hi = N3.frac (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanShifted_exact : atanS q11EdgeS001G008082E2AtanReduced = q11EdgeS001G008082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082E2AtanReduced q11EdgeS001G008082E2AtanRatio q11EdgeS001G008082E2AtanIndex q11EdgeS001G008082E2AtanSeries q11EdgeS001G008082E2AtanShifted
    q11EdgeS001G008082E2AtanIndex_exact q11EdgeS001G008082E2AtanRatio_exact q11EdgeS001G008082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G008082E2AtanSeries.lo = N3.frac (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0144a9369329a727
  have hBridge9 : q11EdgeS001G008082E2AtanSeries.hi = N3.frac (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e2e7f7530f0c6aa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-437484980617846023760790663207351924303255799191712627289303663520520981649938512682329452191382665937602437088063992847777697685285233615006756880611851284191 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G008082E2AtanSeries.lo) = N3.frac (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-437484980607029164618472581604028552686814690462288796197249224344419216241118168292720222863133525753386152749374762552732087295282705925194905749827014971681 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G008082E2AtanSeries.hi) = N3.frac (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G008082E2AtanShifted.lo = N3.frac (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3f66bdb6149e149
  have hBridge21 : q11EdgeS001G008082E2AtanShifted.hi = N3.frac (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bc06ee64f4e7a86
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G008082E2AtanSeries.lo) = q11EdgeS001G008082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G008082E2AtanSeries.hi) = q11EdgeS001G008082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G008082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7901555b837b36af : q11EdgeS001G008082E2AtanPositive.lo = N3.frac (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_798a26e3ce972538 : q11EdgeS001G008082E2AtanPositive.hi = N3.frac (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082E2AtanPositive_exact : atanP q11EdgeS001G008082E2AtanMagnitude = q11EdgeS001G008082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082E2AtanMagnitude q11EdgeS001G008082E2AtanReduced q11EdgeS001G008082E2AtanShifted q11EdgeS001G008082E2AtanPositive
    q11EdgeS001G008082E2AtanReduced_exact q11EdgeS001G008082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E2AtanMagnitude = N3.frac (504277343443195513049) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (504277343443195513049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397745965218195513048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082E2AtanShifted.lo = N3.frac (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3f66bdb6149e149
  have hBridge24 : q11EdgeS001G008082E2AtanShifted.hi = N3.frac (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bc06ee64f4e7a86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (236140292280658990419744833510792974597937163556394988293654787791883702855502412702354221892395871087232508162278411015603715510665365590043285650819587920617060579215663791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082E2AtanShifted.hi) = N3.frac (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (236140292279627414342655084604116116241570682252394051919954356684257901897596437334265772751969042854961222772036676479619490990079923155454807675050177359692476285084507473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082E2AtanShifted.lo) = N3.frac (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082E2AtanPositive.lo = N3.frac (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7901555b837b36af
  have hBridge46 : q11EdgeS001G008082E2AtanPositive.hi = N3.frac (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_798a26e3ce972538
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082E2AtanShifted.hi) = q11EdgeS001G008082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082E2AtanShifted.lo) = q11EdgeS001G008082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082E2AtanValue_exact : atanI q11EdgeS001G008082E2AtanArgument = q11EdgeS001G008082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082E2AtanArgument q11EdgeS001G008082E2AtanMagnitude q11EdgeS001G008082E2AtanPositive q11EdgeS001G008082E2AtanValue
    q11EdgeS001G008082E2AtanMagnitude_exact q11EdgeS001G008082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E2AtanArgument = N3.frac (504277343443195513049) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (504277343443195513049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504277343443195513049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082E2AtanPositive.lo = N3.frac (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7901555b837b36af
  have hBridge10 : q11EdgeS001G008082E2AtanPositive.hi = N3.frac (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_798a26e3ce972538
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1498196672131 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 856584696094448145636766924545539464692653835139565019667141550083102489533271124758011656614185436741754803100333009412257341155132937115910454992350886651765938243453845504 rfl
  have hInt13 : (1545503782985533081116637368632699214396634591361445516159251545029086847466397714421384697161441617488665709222171827015952377986237103287426235270612330859651010169410952529 : Int) * 1099511627776 < ((1498196672131 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 277645149541565012322803305405223641550412633814356929888818908962207870920948608509041430376740353711027432949866555192436438238016351577067879817367897348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS001G008082E2AtanPositive.lo) = N3.frac (1498196672131) 1099511627776 := root129_rdn_cert (1498196672131 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1498196672133 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 856584748389659788137455727408480481469898876254610919816228602438418386042949758235730674970803650277502220849614575831576554146272129008397311421832801508716702187957256191 rfl
  have hInt17 : (1545503782986564657199398266767556138542798923815200268064167308481482258172083492084699698104139544387272260047368190504200513687073543545038182143347487864040486137590702767 : Int) * 1099511627776 ≤ (1498196672133 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 277645097246353369822114502542282624773167592699311029739731856606891974411269975031322412020122140175280015200584988773117225246877159684581023387885982491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS001G008082E2AtanPositive.hi) = N3.frac (1498196672133) 1099511627776 := root129_rup_cert (1498196672133 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082E2AtanValue.lo = N3.frac (1498196672131) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082E2AtanValue.hi = N3.frac (1498196672133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1498196672131 : Int) * 1099511627776 = (1498196672131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082E2AtanPositive.lo) = q11EdgeS001G008082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1498196672133 : Int) * 1099511627776 = (1498196672133 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082E2AtanPositive.hi) = q11EdgeS001G008082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082E2 : EV := ⟨⟨((-354245103395 : Rat) / 549755813888), ((-44280637897 : Rat) / 68719476736)⟩, ⟨((-1951249774011 : Rat) / 2199023255552), ((-975624885921 : Rat) / 1099511627776)⟩, ⟨((1498196672131 : Rat) / 1099511627776), ((1498196672133 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082E2AtU_exact : edge q11EdgeS001G008082E2U q11EdgeS001G008082Y = q11EdgeS001G008082E2 := by
  refine q11Edge082_exact q11EdgeS001G008082E2U q11EdgeS001G008082Y q11EdgeS001G008082E2LogArgument q11EdgeS001G008082E2AtanArgument q11EdgeS001G008082E2LogValue q11EdgeS001G008082E2AtanValue q11EdgeS001G008082E2
    q11EdgeS001G008082E2LogArgument_exact q11EdgeS001G008082E2AtanArgument_exact q11EdgeS001G008082E2LogValue_exact q11EdgeS001G008082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082E2U = N3.frac (504277343443195513049) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (504277343443195513049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504277343443195513049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082E2LogValue.lo = N3.frac (-1951249774011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082E2LogValue.hi = N3.frac (-975624885921) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1951249774011 : Int) * (2199023255552 : Int) = (-1951249774011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) = N3.frac (-1951249774011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-975624885921 : Int) * (1099511627776 : Int) = (-975624885921 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) = N3.frac (-975624885921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082E2AtanValue.lo = N3.frac (1498196672131) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082E2AtanValue.hi = N3.frac (1498196672133) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1951249774011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4150273029563 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4150273029563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (504277343443195513049 : Int) * (-4150273029563 : Int) * (2752586254046476700638521589760000 : Int) = (-2092888657911972475739601329267587 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2092888657911972475739601329267587) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1498196672131 : Int) * (4300916021947619844747689984 : Int) = (498765488544449617960859375 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.lo) = N3.frac (498765488544449617960859375) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2092888657911972475739601329267587 : Int) * 4300916021947619844747689984 + (498765488544449617960859375 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (-1773678745243524720244651329267587 : Int) * 2752586254046476700638521589760000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.lo)) = N3.frac (-1773678745243524720244651329267587) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-975624885921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2075136513697 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2075136513697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (504277343443195513049 : Int) * (-2075136513697 : Int) * (1376293127023238350319260794880000 : Int) = (-1046444328409097458905655130732153 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1046444328409097458905655130732153) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1498196672133 : Int) * (4300916021947619844747689984 : Int) = (498765488545115439074765625 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.hi) = N3.frac (498765488545115439074765625) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1046444328409097458905655130732153 : Int) * 4300916021947619844747689984 + (498765488545115439074765625 : Int) * 1376293127023238350319260794880000) * (1376293127023238350319260794880000 : Int) = (-886839372074660518401730130732153 : Int) * 1376293127023238350319260794880000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.hi)) = N3.frac (-886839372074660518401730130732153) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-708490206790 : Int) * 2752586254046476700638521589760000 ≤ (-1773678745243524720244651329267587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2298669226411482168375214224703488 rfl
  have hInt80 : (-1773678745243524720244651329267587 : Int) * 1099511627776 < ((-708490206790 : Int)+1) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453917027634994532263307365056511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.lo))) = N3.frac (-708490206790) 1099511627776 := root129_rdn_cert (-708490206790 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376293127023238350319260794880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-708490206352 : Int)-1) * 1376293127023238350319260794880000 < (-886839372074660518401730130732153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254074653510086058979178181558271 rfl
  have hInt84 : (-886839372074660518401730130732153 : Int) * 1099511627776 ≤ (-708490206352 : Int) * 1376293127023238350319260794880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122218473513152291340082613321728 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.hi))) = N3.frac (-708490206352) 1099511627776 := root129_rup_cert (-708490206352 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082E2.g.lo = N3.frac (-354245103395) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-708490206790 : Int) * 549755813888 = (-354245103395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.lo))) = q11EdgeS001G008082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082E2.g.hi = N3.frac (-44280637897) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-708490206352 : Int) * 68719476736 = (-44280637897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082E2AtanValue.hi))) = q11EdgeS001G008082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082E2.l.lo = N3.frac (-1951249774011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1951249774011 : Int) * 2199023255552 = (-1951249774011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.lo) = q11EdgeS001G008082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082E2.l.hi = N3.frac (-975624885921) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-975624885921 : Int) * 1099511627776 = (-975624885921 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082E2LogValue.hi) = q11EdgeS001G008082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082E2.a.lo = N3.frac (1498196672131) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1498196672131 : Int) * 1099511627776 = (1498196672131 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082E2AtanValue.lo = q11EdgeS001G008082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082E2.a.hi = N3.frac (1498196672133) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1498196672133 : Int) * 1099511627776 = (1498196672133 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082E2AtanValue.hi = q11EdgeS001G008082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082E2_exact : edge (q11EdgeS001G008082X - 2) q11EdgeS001G008082Y = q11EdgeS001G008082E2 := by
  rw [q11EdgeS001G008082E2U_exact]
  exact q11EdgeS001G008082E2AtU_exact

end Li2Lean.P0.Q11Data
end
