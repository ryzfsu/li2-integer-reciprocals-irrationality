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
def q11EdgeS001G008082F00U : Rat := ((3633605611228523025549 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082F00LogArgument : Rat := ((13214438672497926420957933284084068906751401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082F00AtanArgument : Rat := ((3633605611228523025549 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082F00U_exact : q11EdgeS001G008082X + frequencyEdge 0 = q11EdgeS001G008082F00U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 2 + (1 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (3633605611228523025549 : Int) * 1251731307114131005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G008082X + frequencyEdge 0) = N3.frac (3633605611228523025549) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082F00U = N3.frac (3633605611228523025549) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633605611228523025549 : Int) * 1251731307114131005000 = (3633605611228523025549 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X + frequencyEdge 0) = q11EdgeS001G008082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082F00LogArgument_exact : q11EdgeS001G008082F00U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082F00LogArgument := by
  have hBridge1 : q11EdgeS001G008082F00U = N3.frac (3633605611228523025549) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633605611228523025549 : Int) * (3633605611228523025549 : Int) * (1566831265209650953128772956302310025000000 : Int) = (13203089737951408416807308284084068906751401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082F00U * q11EdgeS001G008082F00U) = N3.frac (13203089737951408416807308284084068906751401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00U ^ 2) = (q11EdgeS001G008082F00U * q11EdgeS001G008082F00U) := pow_two q11EdgeS001G008082F00U
  have hBridge8 : (q11EdgeS001G008082F00U ^ 2) = N3.frac (13203089737951408416807308284084068906751401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13203089737951408416807308284084068906751401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (13214438672497926420957933284084068906751401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082F00U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (13214438672497926420957933284084068906751401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082F00LogArgument = N3.frac (13214438672497926420957933284084068906751401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13214438672497926420957933284084068906751401 : Int) * 1566831265209650953128772956302310025000000 = (13214438672497926420957933284084068906751401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082F00U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082F00AtanArgument_exact : q11EdgeS001G008082F00U / q11EdgeS001G008082Y = q11EdgeS001G008082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G008082F00U = N3.frac (3633605611228523025549) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633605611228523025549 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (3633605611228523025549 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082F00U / q11EdgeS001G008082Y) = N3.frac (3633605611228523025549) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082F00AtanArgument = N3.frac (3633605611228523025549) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633605611228523025549 : Int) * 106531378225000000000 = (3633605611228523025549 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082F00U / q11EdgeS001G008082Y) = q11EdgeS001G008082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082F00LogK : Int := 3
def q11EdgeS001G008082F00LogDown : Rat := ((289785291849 : Rat) / 274877906944)
def q11EdgeS001G008082F00LogUp : Rat := ((1159141167397 : Rat) / 1099511627776)
def q11EdgeS001G008082F00LogY : Rat := ((14907384905 : Rat) / 564663198793)
theorem q11EdgeS001G008082F00LogK_exact : logRed q11EdgeS001G008082F00LogArgument = q11EdgeS001G008082F00LogK := by
  have hBridge1 : q11EdgeS001G008082F00LogArgument = N3.frac (13214438672497926420957933284084068906751401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (580835606640138567216381461907056351208601 : Int) * 13214438672497926420957933284084068906751401 + (-4898687352733050034115656493953757769888600 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082F00LogArgument.num = (13214438672497926420957933284084068906751401 : Int) ∧ q11EdgeS001G008082F00LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (580835606640138567216381461907056351208601) (-4898687352733050034115656493953757769888600) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13214438672497926420957933284084068906751401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13214438672497926420957933284084068906751401 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13214438672497926420957933284084068906751401 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12534650121677207625030183650418480200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13214438672497926420957933284084068906751401 : Int) * 1 * (12534650121677207625030183650418480200000000 : Int) = (13214438672497926420957933284084068906751401 : Int) * 1566831265209650953128772956302310025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082F00LogArgument / pow2z (3 : Int)) = N3.frac (13214438672497926420957933284084068906751401) (12534650121677207625030183650418480200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12534650121677207625030183650418480200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12534650121677207625030183650418480199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13214438672497926420957933284084068906751401 : Int) * 3 ≤ (4 : Int) * 12534650121677207625030183650418480200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10495284469215051237246934749421714079745797 rfl
  have hBridge42 : (q11EdgeS001G008082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12534650121677207625030183650418480200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12534650121677207625030183650418480199999999 rfl
  have hInt45 : (2 : Int) * 12534650121677207625030183650418480200000000 ≤ (13214438672497926420957933284084068906751401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14574015774139364012813432551415246320254203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G008082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13214438672497926420957933284084068906751401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G008082F00LogDown_exact : rdn (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK) = q11EdgeS001G008082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogArgument = N3.frac (13214438672497926420957933284084068906751401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12534650121677207625030183650418480200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13214438672497926420957933284084068906751401 : Int) * 1 * (12534650121677207625030183650418480200000000 : Int) = (13214438672497926420957933284084068906751401 : Int) * 1566831265209650953128772956302310025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK) = N3.frac (13214438672497926420957933284084068906751401) (12534650121677207625030183650418480200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12534650121677207625030183650418480200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159141167396 : Int) * 12534650121677207625030183650418480200000000 ≤ (13214438672497926420957933284084068906751401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2987751129175320121734133931470110478514176 rfl
  have hInt18 : (13214438672497926420957933284084068906751401 : Int) * 1099511627776 < ((1159141167396 : Int)+1) * 12534650121677207625030183650418480200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9546898992501887503296049718948369721485823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK)) = N3.frac (1159141167396) 1099511627776 := root129_rdn_cert (1159141167396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F00LogDown = N3.frac (289785291849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159141167396 : Int) * 274877906944 = (289785291849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK)) = q11EdgeS001G008082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F00LogUp_exact : rup (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK) = q11EdgeS001G008082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogArgument = N3.frac (13214438672497926420957933284084068906751401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12534650121677207625030183650418480200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13214438672497926420957933284084068906751401 : Int) * 1 * (12534650121677207625030183650418480200000000 : Int) = (13214438672497926420957933284084068906751401 : Int) * 1566831265209650953128772956302310025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK) = N3.frac (13214438672497926420957933284084068906751401) (12534650121677207625030183650418480200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12534650121677207625030183650418480200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159141167397 : Int)-1) * 12534650121677207625030183650418480200000000 < (13214438672497926420957933284084068906751401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987751129175320121734133931470110478514175 rfl
  have hInt18 : (13214438672497926420957933284084068906751401 : Int) * 1099511627776 ≤ (1159141167397 : Int) * 12534650121677207625030183650418480200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9546898992501887503296049718948369721485824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK)) = N3.frac (1159141167397) 1099511627776 := root129_rup_cert (1159141167397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F00LogUp = N3.frac (1159141167397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159141167397 : Int) * 1099511627776 = (1159141167397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082F00LogArgument / pow2z q11EdgeS001G008082F00LogK)) = q11EdgeS001G008082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F00LogY_exact : logCoordinate q11EdgeS001G008082F00LogDown = q11EdgeS001G008082F00LogY := by
  have hBridge1 : q11EdgeS001G008082F00LogDown = N3.frac (289785291849) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289785291849 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (14907384905 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082F00LogDown - (1 : Rat)) = N3.frac (14907384905) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289785291849 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (564663198793 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082F00LogDown + (1 : Rat)) = N3.frac (564663198793) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14907384905 : Int) * 274877906944 * (564663198793 : Int) = (14907384905 : Int) * 274877906944 * (564663198793 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082F00LogDown - (1 : Rat)) / (q11EdgeS001G008082F00LogDown + (1 : Rat))) = N3.frac (14907384905) (564663198793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082F00LogDown = ((q11EdgeS001G008082F00LogDown - (1 : Rat)) / (q11EdgeS001G008082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082F00LogDown = N3.frac (14907384905) (564663198793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt23 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14907384905 : Int) * 564663198793 = (14907384905 : Int) * 564663198793 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082F00LogDown = q11EdgeS001G008082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082F00LogH0 : Rat := ((326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476 : Rat) / 326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651)
def q11EdgeS001G008082F00LogH1 : Rat := ((341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513 : Rat) / 1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499)
def q11EdgeS001G008082F00LogH2 : Rat := ((3210616066416213196589913225221759728628635048383398464650201561488898976 : Rat) / 16045087999807370164259379580029402513059415942676738093428318821922384255)
def q11EdgeS001G008082F00LogH3 : Rat := ((10069980564503563121211726695435872036186402001999 : Rat) / 70451650325070574484976351121646120053234975899093)
def q11EdgeS001G008082F00LogH4 : Rat := ((3509289879904925799956564 : Rat) / 31565608279043160629028051)
def q11EdgeS001G008082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F00LogP1 : Rat := ((222230124705821859025 : Rat) / 318844528071143036656849)
def q11EdgeS001G008082F00LogP2 : Rat := ((49386228326765135004257034877506973950625 : Rat) / 101661833080909919891740766409301760538578608801)
def q11EdgeS001G008082F00LogP3 : Rat := ((10975107679807207958703264141960501278088399138732386060640625 : Rat) / 32414319191530040735877534505109904066786698874094420390764280448328049)
def q11EdgeS001G008082F00LogP4 : Rat := ((2438999548343379026317491244479349127145925943783233735458339224482862319937890625 : Rat) / 10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601)
def q11EdgeS001G008082F00LogP5 : Rat := ((542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625 : Rat) / 3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249)
def q11EdgeS001G008082F00LogP6 : Rat := ((120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625 : Rat) / 1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401)
theorem q11EdgeS001G008082F00LogH6_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 6 0 = q11EdgeS001G008082F00LogH6 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082F00LogH5_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 5 1 = q11EdgeS001G008082F00LogH5 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (222230124705821859025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 318844528071143036656849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH6)) = q11EdgeS001G008082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 5 0 q11EdgeS001G008082F00LogH6 q11EdgeS001G008082F00LogH5 q11EdgeS001G008082F00LogH6_exact hBridge32
theorem q11EdgeS001G008082F00LogH4_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 4 2 = q11EdgeS001G008082F00LogH4 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH4 = N3.frac (3509289879904925799956564) (31565608279043160629028051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3507289808782573403225339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (222230124705821859025 : Int) * (1 : Int) * (3507289808782573403225339 : Int) = (222230124705821859025 : Int) * 318844528071143036656849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH5) = N3.frac (222230124705821859025) (3507289808782573403225339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3507289808782573403225339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31565608279043160629028051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3507289808782573403225339 + (222230124705821859025 : Int) * 9) * (31565608279043160629028051 : Int) = (3509289879904925799956564 : Int) * 9 * 3507289808782573403225339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH5)) = N3.frac (3509289879904925799956564) (31565608279043160629028051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31565608279043160629028051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31565608279043160629028051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3509289879904925799956564 : Int) * 31565608279043160629028051 = (3509289879904925799956564 : Int) * 31565608279043160629028051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH5)) = q11EdgeS001G008082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 4 1 q11EdgeS001G008082F00LogH5 q11EdgeS001G008082F00LogH4 q11EdgeS001G008082F00LogH5_exact hBridge32
theorem q11EdgeS001G008082F00LogH3_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 3 3 = q11EdgeS001G008082F00LogH3 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH3 = N3.frac (10069980564503563121211726695435872036186402001999) (70451650325070574484976351121646120053234975899093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F00LogH4 = N3.frac (3509289879904925799956564) (31565608279043160629028051) := rfl
  have hInt19 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31565608279043160629028051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10064521475010082069282335874520874293319282271299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (222230124705821859025 : Int) * (3509289879904925799956564 : Int) * (10064521475010082069282335874520874293319282271299 : Int) = (779869927640150275627260130713963266731390100 : Int) * 318844528071143036656849 * 31565608279043160629028051 := rfl
  have hBridge23 : ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH4) = N3.frac (779869927640150275627260130713963266731390100) (10064521475010082069282335874520874293319282271299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10064521475010082069282335874520874293319282271299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70451650325070574484976351121646120053234975899093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10064521475010082069282335874520874293319282271299 + (779869927640150275627260130713963266731390100 : Int) * 7) * (70451650325070574484976351121646120053234975899093 : Int) = (10069980564503563121211726695435872036186402001999 : Int) * 7 * 10064521475010082069282335874520874293319282271299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH4)) = N3.frac (10069980564503563121211726695435872036186402001999) (70451650325070574484976351121646120053234975899093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70451650325070574484976351121646120053234975899093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70451650325070574484976351121646120053234975899093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10069980564503563121211726695435872036186402001999 : Int) * 70451650325070574484976351121646120053234975899093 = (10069980564503563121211726695435872036186402001999 : Int) * 70451650325070574484976351121646120053234975899093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH4)) = q11EdgeS001G008082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 3 2 q11EdgeS001G008082F00LogH4 q11EdgeS001G008082F00LogH3 q11EdgeS001G008082F00LogH4_exact hBridge32
theorem q11EdgeS001G008082F00LogH2_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 2 4 = q11EdgeS001G008082F00LogH2 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH2 = N3.frac (3210616066416213196589913225221759728628635048383398464650201561488898976) (16045087999807370164259379580029402513059415942676738093428318821922384255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F00LogH3 = N3.frac (10069980564503563121211726695435872036186402001999) (70451650325070574484976351121646120053234975899093) := rfl
  have hInt19 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70451650325070574484976351121646120053234975899093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3209017599961474032851875916005880502611883188535347618685663764384476851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (222230124705821859025 : Int) * (10069980564503563121211726695435872036186402001999 : Int) * (3209017599961474032851875916005880502611883188535347618685663764384476851 : Int) = (319693290947832747607461843175845203350371969610169192907559420884425 : Int) * 318844528071143036656849 * 70451650325070574484976351121646120053234975899093 := rfl
  have hBridge23 : ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH3) = N3.frac (319693290947832747607461843175845203350371969610169192907559420884425) (3209017599961474032851875916005880502611883188535347618685663764384476851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3209017599961474032851875916005880502611883188535347618685663764384476851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16045087999807370164259379580029402513059415942676738093428318821922384255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3209017599961474032851875916005880502611883188535347618685663764384476851 + (319693290947832747607461843175845203350371969610169192907559420884425 : Int) * 5) * (16045087999807370164259379580029402513059415942676738093428318821922384255 : Int) = (3210616066416213196589913225221759728628635048383398464650201561488898976 : Int) * 5 * 3209017599961474032851875916005880502611883188535347618685663764384476851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH3)) = N3.frac (3210616066416213196589913225221759728628635048383398464650201561488898976) (16045087999807370164259379580029402513059415942676738093428318821922384255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16045087999807370164259379580029402513059415942676738093428318821922384255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16045087999807370164259379580029402513059415942676738093428318821922384255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3210616066416213196589913225221759728628635048383398464650201561488898976 : Int) * 16045087999807370164259379580029402513059415942676738093428318821922384255 = (3210616066416213196589913225221759728628635048383398464650201561488898976 : Int) * 16045087999807370164259379580029402513059415942676738093428318821922384255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH3)) = q11EdgeS001G008082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 2 3 q11EdgeS001G008082F00LogH3 q11EdgeS001G008082F00LogH2 q11EdgeS001G008082F00LogH3_exact hBridge32
theorem q11EdgeS001G008082F00LogH1_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 1 5 = q11EdgeS001G008082F00LogH1 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH1 = N3.frac (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513) (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F00LogH2 = N3.frac (3210616066416213196589913225221759728628635048383398464650201561488898976) (16045087999807370164259379580029402513059415942676738093428318821922384255) := rfl
  have hInt19 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16045087999807370164259379580029402513059415942676738093428318821922384255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (222230124705821859025 : Int) * (3210616066416213196589913225221759728628635048383398464650201561488898976 : Int) * (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) = (142699121764438058980407452201620387036160777259106268807773006980281531306201109228147771680 : Int) * 318844528071143036656849 * 16045087999807370164259379580029402513059415942676738093428318821922384255 := rfl
  have hBridge23 : ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH2) = N3.frac (142699121764438058980407452201620387036160777259106268807773006980281531306201109228147771680) (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 + (142699121764438058980407452201620387036160777259106268807773006980281531306201109228147771680 : Int) * 3) * (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) = (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513 : Int) * 3 * 1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH2)) = N3.frac (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513) (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513 : Int) * 1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 = (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513 : Int) * 1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH2)) = q11EdgeS001G008082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 1 4 q11EdgeS001G008082F00LogH2 q11EdgeS001G008082F00LogH1 q11EdgeS001G008082F00LogH2_exact hBridge32
theorem q11EdgeS001G008082F00LogH0_exact : hsum (q11EdgeS001G008082F00LogY ^ 2) 0 6 = q11EdgeS001G008082F00LogH0 := by
  have hBridge1 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt2 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge6 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge8 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F00LogH0 = N3.frac (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476) (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F00LogH1 = N3.frac (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513) (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499) := rfl
  have hInt19 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (222230124705821859025 : Int) * (341201933199000525704128946653135974401819440377675714524018548585911858179166614583907771472513 : Int) * (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) = (75825348164681386296736179451156382825208645359138490620217463964485181872717203640453563889729686691485987348479825 : Int) * 318844528071143036656849 * 1023177702231708262935445617602803062044349838801249824765632326736794729943581240424038871102499 := rfl
  have hBridge23 : ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH1) = N3.frac (75825348164681386296736179451156382825208645359138490620217463964485181872717203640453563889729686691485987348479825) (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 + (75825348164681386296736179451156382825208645359138490620217463964485181872717203640453563889729686691485987348479825 : Int) * 1) * (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) = (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476 : Int) * 1 * 326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH1)) = N3.frac (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476) (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476 : Int) * 326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 = (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476 : Int) * 326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F00LogY ^ 2) * q11EdgeS001G008082F00LogH1)) = q11EdgeS001G008082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 0 5 q11EdgeS001G008082F00LogH1 q11EdgeS001G008082F00LogH0 q11EdgeS001G008082F00LogH1_exact hBridge32
theorem q11EdgeS001G008082F00LogP0_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F00LogP0 := by
  have hBridge1 : q11EdgeS001G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082F00LogP1_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F00LogP1 := by
  have hBridge1 : q11EdgeS001G008082F00LogP1 = N3.frac (222230124705821859025) (318844528071143036656849) := rfl
  have hBridge2 : q11EdgeS001G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt4 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge8 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge10 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (222230124705821859025 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 1 * 318844528071143036656849 := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogP0 * (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222230124705821859025 : Int) * 318844528071143036656849 = (222230124705821859025 : Int) * 318844528071143036656849 := rfl
  have hBridge19 : (q11EdgeS001G008082F00LogP0 * (q11EdgeS001G008082F00LogY ^ 2)) = q11EdgeS001G008082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 0 q11EdgeS001G008082F00LogP0 q11EdgeS001G008082F00LogP1 q11EdgeS001G008082F00LogP0_exact hBridge19
theorem q11EdgeS001G008082F00LogP2_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F00LogP2 := by
  have hBridge1 : q11EdgeS001G008082F00LogP2 = N3.frac (49386228326765135004257034877506973950625) (101661833080909919891740766409301760538578608801) := rfl
  have hBridge2 : q11EdgeS001G008082F00LogP1 = N3.frac (222230124705821859025) (318844528071143036656849) := rfl
  have hBridge3 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt4 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge8 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge10 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge9.trans hBridge8
  have hInt11 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101661833080909919891740766409301760538578608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222230124705821859025 : Int) * (222230124705821859025 : Int) * (101661833080909919891740766409301760538578608801 : Int) = (49386228326765135004257034877506973950625 : Int) * 318844528071143036656849 * 318844528071143036656849 := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogP1 * (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (49386228326765135004257034877506973950625) (101661833080909919891740766409301760538578608801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101661833080909919891740766409301760538578608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101661833080909919891740766409301760538578608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49386228326765135004257034877506973950625 : Int) * 101661833080909919891740766409301760538578608801 = (49386228326765135004257034877506973950625 : Int) * 101661833080909919891740766409301760538578608801 := rfl
  have hBridge19 : (q11EdgeS001G008082F00LogP1 * (q11EdgeS001G008082F00LogY ^ 2)) = q11EdgeS001G008082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 1 q11EdgeS001G008082F00LogP1 q11EdgeS001G008082F00LogP2 q11EdgeS001G008082F00LogP1_exact hBridge19
theorem q11EdgeS001G008082F00LogP3_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F00LogP3 := by
  have hBridge1 : q11EdgeS001G008082F00LogP3 = N3.frac (10975107679807207958703264141960501278088399138732386060640625) (32414319191530040735877534505109904066786698874094420390764280448328049) := rfl
  have hBridge2 : q11EdgeS001G008082F00LogP2 = N3.frac (49386228326765135004257034877506973950625) (101661833080909919891740766409301760538578608801) := rfl
  have hBridge3 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt4 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge8 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge10 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge9.trans hBridge8
  have hInt11 : (101661833080909919891740766409301760538578608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32414319191530040735877534505109904066786698874094420390764280448328049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49386228326765135004257034877506973950625 : Int) * (222230124705821859025 : Int) * (32414319191530040735877534505109904066786698874094420390764280448328049 : Int) = (10975107679807207958703264141960501278088399138732386060640625 : Int) * 101661833080909919891740766409301760538578608801 * 318844528071143036656849 := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogP2 * (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (10975107679807207958703264141960501278088399138732386060640625) (32414319191530040735877534505109904066786698874094420390764280448328049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32414319191530040735877534505109904066786698874094420390764280448328049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32414319191530040735877534505109904066786698874094420390764280448328049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10975107679807207958703264141960501278088399138732386060640625 : Int) * 32414319191530040735877534505109904066786698874094420390764280448328049 = (10975107679807207958703264141960501278088399138732386060640625 : Int) * 32414319191530040735877534505109904066786698874094420390764280448328049 := rfl
  have hBridge19 : (q11EdgeS001G008082F00LogP2 * (q11EdgeS001G008082F00LogY ^ 2)) = q11EdgeS001G008082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 2 q11EdgeS001G008082F00LogP2 q11EdgeS001G008082F00LogP3 q11EdgeS001G008082F00LogP2_exact hBridge19
theorem q11EdgeS001G008082F00LogP4_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F00LogP4 := by
  have hBridge1 : q11EdgeS001G008082F00LogP4 = N3.frac (2438999548343379026317491244479349127145925943783233735458339224482862319937890625) (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601) := rfl
  have hBridge2 : q11EdgeS001G008082F00LogP3 = N3.frac (10975107679807207958703264141960501278088399138732386060640625) (32414319191530040735877534505109904066786698874094420390764280448328049) := rfl
  have hBridge3 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt4 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge8 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge10 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge9.trans hBridge8
  have hInt11 : (32414319191530040735877534505109904066786698874094420390764280448328049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10975107679807207958703264141960501278088399138732386060640625 : Int) * (222230124705821859025 : Int) * (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 : Int) = (2438999548343379026317491244479349127145925943783233735458339224482862319937890625 : Int) * 32414319191530040735877534505109904066786698874094420390764280448328049 * 318844528071143036656849 := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogP3 * (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (2438999548343379026317491244479349127145925943783233735458339224482862319937890625) (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2438999548343379026317491244479349127145925943783233735458339224482862319937890625 : Int) * 10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 = (2438999548343379026317491244479349127145925943783233735458339224482862319937890625 : Int) * 10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 := rfl
  have hBridge19 : (q11EdgeS001G008082F00LogP3 * (q11EdgeS001G008082F00LogY ^ 2)) = q11EdgeS001G008082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 3 q11EdgeS001G008082F00LogP3 q11EdgeS001G008082F00LogP4 q11EdgeS001G008082F00LogP3_exact hBridge19
theorem q11EdgeS001G008082F00LogP5_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F00LogP5 := by
  have hBridge1 : q11EdgeS001G008082F00LogP5 = N3.frac (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625) (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249) := rfl
  have hBridge2 : q11EdgeS001G008082F00LogP4 = N3.frac (2438999548343379026317491244479349127145925943783233735458339224482862319937890625) (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601) := rfl
  have hBridge3 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt4 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge8 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge10 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge9.trans hBridge8
  have hInt11 : (10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2438999548343379026317491244479349127145925943783233735458339224482862319937890625 : Int) * (222230124705821859025 : Int) * (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 : Int) = (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625 : Int) * 10335128305370790534701470884876798606508584230315654795612447744816108383268497378020594657601 * 318844528071143036656849 := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogP4 * (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625) (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625 : Int) * 3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 = (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625 : Int) * 3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 := rfl
  have hBridge19 : (q11EdgeS001G008082F00LogP4 * (q11EdgeS001G008082F00LogY ^ 2)) = q11EdgeS001G008082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 4 q11EdgeS001G008082F00LogP4 q11EdgeS001G008082F00LogP5 q11EdgeS001G008082F00LogP4_exact hBridge19
theorem q11EdgeS001G008082F00LogP6_exact : (q11EdgeS001G008082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F00LogP6 := by
  have hBridge1 : q11EdgeS001G008082F00LogP6 = N3.frac (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625) (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401) := rfl
  have hBridge2 : q11EdgeS001G008082F00LogP5 = N3.frac (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625) (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249) := rfl
  have hBridge3 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hInt4 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge8 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge10 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge9.trans hBridge8
  have hInt11 : (3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542019173785792310970394486035166142017505857725913604247949599478190381098295782803873783474619140625 : Int) * (222230124705821859025 : Int) * (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 : Int) = (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625 : Int) * 3295299107080661984905989941807509574187155654951268574410923335706993073060899044589702559954066466050565196886559249 * 318844528071143036656849 := rfl
  have hBridge15 : (q11EdgeS001G008082F00LogP5 * (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625) (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625 : Int) * 1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 = (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625 : Int) * 1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 := rfl
  have hBridge19 : (q11EdgeS001G008082F00LogP5 * (q11EdgeS001G008082F00LogY ^ 2)) = q11EdgeS001G008082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00LogY ^ 2) 5 q11EdgeS001G008082F00LogP5 q11EdgeS001G008082F00LogP6 q11EdgeS001G008082F00LogP5_exact hBridge19
def q11EdgeS001G008082F00LogPositive : QI := ⟨((2344438938485 : Rat) / 1099511627776), ((2344438938487 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082F00LogPositive_exact : logPos q11EdgeS001G008082F00LogArgument q11EdgeS001G008082F00LogK = q11EdgeS001G008082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082F00LogArgument q11EdgeS001G008082F00LogK q11EdgeS001G008082F00LogDown q11EdgeS001G008082F00LogUp q11EdgeS001G008082F00LogY q11EdgeS001G008082F00LogH0 q11EdgeS001G008082F00LogP6 q11EdgeS001G008082F00LogPositive
    q11EdgeS001G008082F00LogDown_exact q11EdgeS001G008082F00LogUp_exact q11EdgeS001G008082F00LogY_exact q11EdgeS001G008082F00LogH0_exact q11EdgeS001G008082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00LogDown = N3.frac (289785291849) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G008082F00LogUp = N3.frac (1159141167397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082F00LogY = N3.frac (14907384905) (564663198793) := rfl
  have hBridge7 : q11EdgeS001G008082F00LogH0 = N3.frac (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476) (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651) := rfl
  have hBridge8 : q11EdgeS001G008082F00LogP6 = N3.frac (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625) (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289785291849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289785291848 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (564663198793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564663198792 rfl
  have hInt15 : (0 : Int) * 564663198793 ≤ (14907384905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14907384905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G008082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14907384905 : Int) * (326310436949150217891989740418394604227353618485534727357301627698956799414901722618021006999342309825697440479117845476 : Int) * (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) = (4864435282119716210780508776728044107392300520308389355459528826291358475844818771814383440714894894423435205295537337365044939780 : Int) * 564663198793 * 326234611600985536505693004238943447844528409840175588866681410234992314233029005414380553435452580139005954491769365651 := rfl
  have hBridge21 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0) = N3.frac (4864435282119716210780508776728044107392300520308389355459528826291358475844818771814383440714894894423435205295537337365044939780) (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4864435282119716210780508776728044107392300520308389355459528826291358475844818771814383440714894894423435205295537337365044939780 : Int) * (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) = (9728870564239432421561017553456088214784601040616778710919057652582716951689637543628766881429789788846870410591074674730089879560 : Int) * 1 * 184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) = N3.frac (9728870564239432421561017553456088214784601040616778710919057652582716951689637543628766881429789788846870410591074674730089879560) (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (593284897071033907959506544842942293999814970752769091050908450207564101779794246482988850263182341962133669332662327361263147406848198282313476326493993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14907384905 : Int) * (120452988583363155573879803022185977972102304816689286879240265304614507035282032730854289259861583297383193239785400390625 : Int) * (593284897071033907959506544842942293999814970752769091050908450207564101779794246482988850263182341962133669332662327361263147406848198282313476326493993 : Int) = (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * 564663198793 * 1050688088650392713675214801051186900206348774458530433402344412251752562178055146912179530357535315040326330078418795072734743577479520146401 := rfl
  have hBridge31 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) = N3.frac (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625) (593284897071033907959506544842942293999814970752769091050908450207564101779794246482988850263182341962133669332662327361263147406848198282313476326493993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (564663198793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14907384905 : Int) * (14907384905 : Int) * (318844528071143036656849 : Int) = (222230124705821859025 : Int) * 564663198793 * 564663198793 := rfl
  have hBridge36 : (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) = N3.frac (222230124705821859025) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G008082F00LogY ^ 2) = (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogY) := pow_two q11EdgeS001G008082F00LogY
  have hBridge38 : (q11EdgeS001G008082F00LogY ^ 2) = N3.frac (222230124705821859025) (318844528071143036656849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 318844528071143036656849 - (222230124705821859025 : Int) * 1) * (318844528071143036656849 : Int) = (318622297946437214797824 : Int) * 1 * 318844528071143036656849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2)) = N3.frac (318622297946437214797824) (318844528071143036656849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (593284897071033907959506544842942293999814970752769091050908450207564101779794246482988850263182341962133669332662327361263147406848198282313476326493993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (318844528071143036656849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (592871385892216506049433446799922978088934837108051565969864245623806295865481658689586965515548326194289129762700970976368741474918124595889857068269568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318622297946437214797824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * 318844528071143036656849 * (592871385892216506049433446799922978088934837108051565969864245623806295865481658689586965515548326194289129762700970976368741474918124595889857068269568 : Int) = (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * 593284897071033907959506544842942293999814970752769091050908450207564101779794246482988850263182341962133669332662327361263147406848198282313476326493993 * (318622297946437214797824 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))) = N3.frac (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625) (592871385892216506049433446799922978088934837108051565969864245623806295865481658689586965515548326194289129762700970976368741474918124595889857068269568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (592871385892216506049433446799922978088934837108051565969864245623806295865481658689586965515548326194289129762700970976368741474918124595889857068269568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * (296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 : Int) = (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * 1 * 592871385892216506049433446799922978088934837108051565969864245623806295865481658689586965515548326194289129762700970976368741474918124595889857068269568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2)))) = N3.frac (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625) (296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G008082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G008082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G008082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G008082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159141167397 : Int) * 274877906944 - (289785291849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G008082F00LogUp - q11EdgeS001G008082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159141167396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289785291849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1159141167396 : Int) = (1 : Int) * 1099511627776 * (289785291849 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G008082F00LogUp - q11EdgeS001G008082F00LogDown) / q11EdgeS001G008082F00LogDown) = N3.frac (1) (1159141167396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9728870564239432421561017553456088214784601040616778710919057652582716951689637543628766881429789788846870410591074674730089879560 : Int) * 296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 - (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * 184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243) * (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) = (172213060866745509762545004608907195266605465605649042450018635256610773999948919898555635723278936210992188815617963533775499545549363521897194259110205 : Int) * 184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 * 296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) = N3.frac (172213060866745509762545004608907195266605465605649042450018635256610773999948919898555635723278936210992188815617963533775499545549363521897194259110205) (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G008082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((172213060866745509762545004608907195266605465605649042450018635256610773999948919898555635723278936210992188815617963533775499545549363521897194259110205 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624) * (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 : Int) = (3315372800208754263352696176147438834985257732226778262714264985539855853900286301137383930547794322199159745975617715919057192464714490912401992894943751614465111645537 : Int) * 3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogK : Rat) * L2.lo)) = N3.frac (3315372800208754263352696176147438834985257732226778262714264985539855853900286301137383930547794322199159745975617715919057192464714490912401992894943751614465111645537) (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9728870564239432421561017553456088214784601040616778710919057652582716951689637543628766881429789788846870410591074674730089879560 : Int) * 296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 + (1795639063769765239535222387857308628123980409940022667298800888870205529021779677149653159466964189236810340903474923222584228515625 : Int) * 184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243) * (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) = (172213060866745509802049064011842030536380358138509832268746204275291272680522539453700157361758089108284558323891175696985327045425811832794047286453955 : Int) * 184212679343604439994631887428803915762519772842919245894252762721719049976591980610835439785476319352956282854596676598898118859243 * 296435692946108253024716723399961489044467418554025782984932122811903147932740829344793482757774163097144564881350485488184370737459062297944928534134784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) = N3.frac (172213060866745509802049064011842030536380358138509832268746204275291272680522539453700157361758089108284558323891175696985327045425811832794047286453955) (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159141167396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((172213060866745509802049064011842030536380358138509832268746204275291272680522539453700157361758089108284558323891175696985327045425811832794047286453955 : Int) * 1159141167396 + (1 : Int) * 3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624) * (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) = (172213060869558620675966631359530344748168682926409428097772647319859442956957850630765587129791526680253973603547705886418991931692677362167805552469699 : Int) * 3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 * 1159141167396 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogUp - q11EdgeS001G008082F00LogDown) / q11EdgeS001G008082F00LogDown)) = N3.frac (172213060869558620675966631359530344748168682926409428097772647319859442956957850630765587129791526680253973603547705886418991931692677362167805552469699) (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G008082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((172213060869558620675966631359530344748168682926409428097772647319859442956957850630765587129791526680253973603547705886418991931692677362167805552469699 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624) * (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 : Int) = (3315372800210095659171026943119906601666632696556001473423942413249211932904341176885542745592337129700780977874371973948446222457403566316273860803276406117253742437023 : Int) * 3260792622407190783271883957399576379489141604094283612834253350930934627260149122792728310335515794068590213694855340370028078112049685277394213875482624 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogUp - q11EdgeS001G008082F00LogDown) / q11EdgeS001G008082F00LogDown)) + ((q11EdgeS001G008082F00LogK : Rat) * L2.hi)) = N3.frac (3315372800210095659171026943119906601666632696556001473423942413249211932904341176885542745592337129700780977874371973948446222457403566316273860803276406117253742437023) (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344438938485 : Int) * 1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 ≤ (3315372800208754263352696176147438834985257732226778262714264985539855853900286301137383930547794322199159745975617715919057192464714490912401992894943751614465111645537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1216454227382270036376475583979048899619027653352565938755836027251266538335990840949269691352939439186004649453109699834635059286691324279521849260762892945960795635712 rfl
  have hInt114 : (3315372800208754263352696176147438834985257732226778262714264985539855853900286301137383930547794322199159745975617715919057192464714490912401992894943751614465111645537 : Int) * 1099511627776 < ((2344438938485 : Int)+1) * 1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338412860176090436909144131425259600427293073087045311565673024515574695518374089581625689780862876558676810781940187045299288873122406569455341651237107054039204364287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogK : Rat) * L2.lo))) = N3.frac (2344438938485) 1099511627776 := root129_rdn_cert (2344438938485 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344438938487 : Int)-1) * 1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 < (3315372800210095659171026943119906601666632696556001473423942413249211932904341176885542745592337129700780977874371973948446222457403566316273860803276406117253742437023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136467439528690736171429388104704971010855299951419385032996426033658642769150475006954532039721567442992661722710226973951387890439690255037964804906265759007897550847 rfl
  have hInt118 : (3315372800210095659171026943119906601666632696556001473423942413249211932904341176885542745592337129700780977874371973948446222457403566316273860803276406117253742437023 : Int) * 1099511627776 ≤ (2344438938487 : Int) * 1554867087558360473285619715404308500046320726439611250321509051766841233854364930530895381133802315744681460235049886879934348159813730848977190912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 418399648029669737114190327299603529035465426488191865288512625733182591085214455523940849094080748301688798512339659905982960269374040593939226107093734240992102449152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogUp - q11EdgeS001G008082F00LogDown) / q11EdgeS001G008082F00LogDown)) + ((q11EdgeS001G008082F00LogK : Rat) * L2.hi))) = N3.frac (2344438938487) 1099511627776 := root129_rup_cert (2344438938487 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G008082F00LogPositive.lo = N3.frac (2344438938485) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G008082F00LogPositive.hi = N3.frac (2344438938487) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344438938485 : Int) * 1099511627776 = (2344438938485 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogK : Rat) * L2.lo))) = q11EdgeS001G008082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344438938487 : Int) * 1099511627776 = (2344438938487 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F00LogY * q11EdgeS001G008082F00LogP6) / ((1 : Rat) - (q11EdgeS001G008082F00LogY ^ 2))))) + ((q11EdgeS001G008082F00LogUp - q11EdgeS001G008082F00LogDown) / q11EdgeS001G008082F00LogDown)) + ((q11EdgeS001G008082F00LogK : Rat) * L2.hi))) = q11EdgeS001G008082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G008082F00LogValue : QI := ⟨((2344438938485 : Rat) / 1099511627776), ((2344438938487 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082F00LogValue_exact : logI q11EdgeS001G008082F00LogArgument = q11EdgeS001G008082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082F00LogArgument q11EdgeS001G008082F00LogK q11EdgeS001G008082F00LogPositive q11EdgeS001G008082F00LogValue q11EdgeS001G008082F00LogK_exact q11EdgeS001G008082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00LogArgument = N3.frac (13214438672497926420957933284084068906751401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (13214438672497926420957933284084068906751401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13214438672497926420957933284084068906751400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F00LogPositive.lo = N3.frac (2344438938485) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082F00LogPositive.hi = N3.frac (2344438938487) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082F00LogValue.lo = N3.frac (2344438938485) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082F00LogValue.hi = N3.frac (2344438938487) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2344438938485 : Int) * 1099511627776 = (2344438938485 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082F00LogPositive.lo = q11EdgeS001G008082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2344438938487 : Int) * 1099511627776 = (2344438938487 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082F00LogPositive.hi = q11EdgeS001G008082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082F00AtanMagnitude : Rat := ((3633605611228523025549 : Rat) / 106531378225000000000)
def q11EdgeS001G008082F00AtanReduced : Rat := ((106531378225000000000 : Rat) / 3633605611228523025549)
def q11EdgeS001G008082F00AtanRatio : Rat := ((106531378225000000000 : Rat) / 3633605611228523025549)
def q11EdgeS001G008082F00AtanDown : Rat := ((16117942013 : Rat) / 549755813888)
def q11EdgeS001G008082F00AtanUp : Rat := ((32235884027 : Rat) / 1099511627776)
def q11EdgeS001G008082F00AtanIndex : Nat := 0
theorem q11EdgeS001G008082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082F00AtanArgument = q11EdgeS001G008082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082F00AtanArgument = N3.frac (3633605611228523025549) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (3633605611228523025549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633605611228523025549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082F00AtanMagnitude = N3.frac (3633605611228523025549) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633605611228523025549 : Int) * 106531378225000000000 = (3633605611228523025549 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082F00AtanArgument = q11EdgeS001G008082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082F00AtanMagnitude = q11EdgeS001G008082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G008082F00AtanMagnitude = N3.frac (3633605611228523025549) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (3633605611228523025549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3527074233003523025548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (3633605611228523025549 : Int) = (106531378225000000000 : Int) * 1 * (3633605611228523025549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082F00AtanMagnitude) = N3.frac (106531378225000000000) (3633605611228523025549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082F00AtanReduced = N3.frac (106531378225000000000) (3633605611228523025549) := rfl
  have hInt14 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 3633605611228523025549 = (106531378225000000000 : Int) * 3633605611228523025549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082F00AtanMagnitude) = q11EdgeS001G008082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082F00AtanIndex_exact : atIdx q11EdgeS001G008082F00AtanReduced = q11EdgeS001G008082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G008082F00AtanReduced = N3.frac (106531378225000000000) (3633605611228523025549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633605611228523025549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633605611228523025548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 3633605611228523025549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2781354585428523025548 rfl
  have hBridge13 : q11EdgeS001G008082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082F00AtanIndex]
theorem q11EdgeS001G008082F00AtanRatio_exact : (q11EdgeS001G008082F00AtanReduced - (q11EdgeS001G008082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082F00AtanReduced * ((q11EdgeS001G008082F00AtanIndex : Rat) / 4)) = q11EdgeS001G008082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G008082F00AtanReduced = N3.frac (106531378225000000000) (3633605611228523025549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 3633605611228523025549) * (3633605611228523025549 : Int) = (106531378225000000000 : Int) * 3633605611228523025549 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082F00AtanReduced - ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (3633605611228523025549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633605611228523025549 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082F00AtanReduced * ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082F00AtanReduced * ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (3633605611228523025549 : Int) = (106531378225000000000 : Int) * 3633605611228523025549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F00AtanReduced - ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F00AtanReduced * ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (3633605611228523025549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082F00AtanRatio = N3.frac (106531378225000000000) (3633605611228523025549) := rfl
  have hInt35 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633605611228523025549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 3633605611228523025549 = (106531378225000000000 : Int) * 3633605611228523025549 := rfl
  have hBridge38 : ((q11EdgeS001G008082F00AtanReduced - ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F00AtanReduced * ((q11EdgeS001G008082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082F00AtanDown_exact : rdn q11EdgeS001G008082F00AtanRatio = q11EdgeS001G008082F00AtanDown := by
  have hBridge1 : q11EdgeS001G008082F00AtanRatio = N3.frac (106531378225000000000) (3633605611228523025549) := rfl
  have hInt2 : 0 < (3633605611228523025549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32235884026 : Int) * 3633605611228523025549 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1604959942731801019726 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((32235884026 : Int)+1) * 3633605611228523025549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028645668496722005822 rfl
  have hBridge5 : (rdn q11EdgeS001G008082F00AtanRatio) = N3.frac (32235884026) 1099511627776 := root129_rdn_cert (32235884026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32235884026 : Int) * 549755813888 = (16117942013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082F00AtanRatio) = q11EdgeS001G008082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082F00AtanUp_exact : rup q11EdgeS001G008082F00AtanRatio = q11EdgeS001G008082F00AtanUp := by
  have hBridge1 : q11EdgeS001G008082F00AtanRatio = N3.frac (106531378225000000000) (3633605611228523025549) := rfl
  have hInt2 : 0 < (3633605611228523025549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32235884027 : Int)-1) * 3633605611228523025549 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604959942731801019725 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (32235884027 : Int) * 3633605611228523025549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028645668496722005823 rfl
  have hBridge5 : (rup q11EdgeS001G008082F00AtanRatio) = N3.frac (32235884027) 1099511627776 := root129_rup_cert (32235884027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F00AtanUp = N3.frac (32235884027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32235884027 : Int) * 1099511627776 = (32235884027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082F00AtanRatio) = q11EdgeS001G008082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082F00AtanH0 : Rat := ((8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G008082F00AtanH1 : Rat := ((9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G008082F00AtanH2 : Rat := ((19119902350191241832958019067663886239231793937136826797780507259678173437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G008082F00AtanH3 : Rat := ((9036999891469793619538319497983071496725367293935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G008082F00AtanH4 : Rat := ((3322207911447620356012463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G008082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F00AtanP1 : Rat := ((259788054734430492169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G008082F00AtanP2 : Rat := ((67489833382699453257081646079599570324561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G008082F00AtanP3 : Rat := ((17533052528842319776180968139541584888710832378202262298862809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G008082F00AtanP4 : Rat := ((4554877610024533525482364245823779144248428172111547456463883810666732182879842721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G008082F00AtanP5 : Rat := ((1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G008082F00AtanP6 : Rat := ((307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G008082F00AtanH6_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 6 0 = q11EdgeS001G008082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082F00AtanH5_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 5 1 = q11EdgeS001G008082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-259788054734430492169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH6)) = q11EdgeS001G008082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F00AtanDown ^ 2) 5 0 q11EdgeS001G008082F00AtanH6 q11EdgeS001G008082F00AtanH5 q11EdgeS001G008082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_072a805e55f477d3 : q11EdgeS001G008082F00AtanH4 = N3.frac (3322207911447620356012463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanH4_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 4 2 = q11EdgeS001G008082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH4 = N3.frac (3322207911447620356012463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_072a805e55f477d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-259788054734430492169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-259788054734430492169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH5) = N3.frac (-259788054734430492169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-259788054734430492169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322207911447620356012463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH5)) = N3.frac (3322207911447620356012463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322207911447620356012463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322207911447620356012463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH5)) = q11EdgeS001G008082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F00AtanDown ^ 2) 4 1 q11EdgeS001G008082F00AtanH5 q11EdgeS001G008082F00AtanH4 q11EdgeS001G008082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fececbfb9ec23f2a : q11EdgeS001G008082F00AtanH3 = N3.frac (9036999891469793619538319497983071496725367293935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanH3_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 3 3 = q11EdgeS001G008082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH3 = N3.frac (9036999891469793619538319497983071496725367293935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fececbfb9ec23f2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F00AtanH4 = N3.frac (3322207911447620356012463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_072a805e55f477d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-259788054734430492169 : Int) * (3322207911447620356012463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-863069930738312406711486349847098199387902247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH4) = N3.frac (-863069930738312406711486349847098199387902247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-863069930738312406711486349847098199387902247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036999891469793619538319497983071496725367293935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH4)) = N3.frac (9036999891469793619538319497983071496725367293935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036999891469793619538319497983071496725367293935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036999891469793619538319497983071496725367293935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH4)) = q11EdgeS001G008082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F00AtanDown ^ 2) 3 2 q11EdgeS001G008082F00AtanH4 q11EdgeS001G008082F00AtanH3 q11EdgeS001G008082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1d031c397e9c227 : q11EdgeS001G008082F00AtanH2 = N3.frac (19119902350191241832958019067663886239231793937136826797780507259678173437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanH2_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 2 4 = q11EdgeS001G008082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH2 = N3.frac (19119902350191241832958019067663886239231793937136826797780507259678173437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1d031c397e9c227
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F00AtanH3 = N3.frac (9036999891469793619538319497983071496725367293935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fececbfb9ec23f2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-259788054734430492169 : Int) * (9036999891469793619538319497983071496725367293935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2347704622440197162224836513605662992536026743896946626001977738695015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH3) = N3.frac (-2347704622440197162224836513605662992536026743896946626001977738695015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2347704622440197162224836513605662992536026743896946626001977738695015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119902350191241832958019067663886239231793937136826797780507259678173437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH3)) = N3.frac (19119902350191241832958019067663886239231793937136826797780507259678173437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119902350191241832958019067663886239231793937136826797780507259678173437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119902350191241832958019067663886239231793937136826797780507259678173437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH3)) = q11EdgeS001G008082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F00AtanDown ^ 2) 2 3 q11EdgeS001G008082F00AtanH3 q11EdgeS001G008082F00AtanH2 q11EdgeS001G008082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bec7708b1143c3c7 : q11EdgeS001G008082F00AtanH1 = N3.frac (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanH1_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 1 5 = q11EdgeS001G008082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH1 = N3.frac (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bec7708b1143c3c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F00AtanH2 = N3.frac (19119902350191241832958019067663886239231793937136826797780507259678173437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1d031c397e9c227
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-259788054734430492169 : Int) * (19119902350191241832958019067663886239231793937136826797780507259678173437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4967122238268448536901730367935954961147080685604007463254639451913511527032640003882852314853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH2) = N3.frac (-4967122238268448536901730367935954961147080685604007463254639451913511527032640003882852314853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4967122238268448536901730367935954961147080685604007463254639451913511527032640003882852314853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH2)) = N3.frac (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH2)) = q11EdgeS001G008082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F00AtanDown ^ 2) 1 4 q11EdgeS001G008082F00AtanH2 q11EdgeS001G008082F00AtanH1 q11EdgeS001G008082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3037d40b491ef79 : q11EdgeS001G008082F00AtanH0 = N3.frac (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanH0_exact : hsum (-q11EdgeS001G008082F00AtanDown ^ 2) 0 6 = q11EdgeS001G008082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge8 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (-259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F00AtanH0 = N3.frac (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3037d40b491ef79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F00AtanH1 = N3.frac (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bec7708b1143c3c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-259788054734430492169 : Int) * (9632005637483025087268762608014222999594023713540700481946249489589741891897341716545028125856027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2502280007752783186365972722149751295570084031914550351128432012067811816101347951874094330296344635223847584044952563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH1) = N3.frac (-2502280007752783186365972722149751295570084031914550351128432012067811816101347951874094330296344635223847584044952563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2502280007752783186365972722149751295570084031914550351128432012067811816101347951874094330296344635223847584044952563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH1)) = N3.frac (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F00AtanDown ^ 2)) * q11EdgeS001G008082F00AtanH1)) = q11EdgeS001G008082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F00AtanDown ^ 2) 0 5 q11EdgeS001G008082F00AtanH1 q11EdgeS001G008082F00AtanH0 q11EdgeS001G008082F00AtanH1_exact hBridge33
theorem q11EdgeS001G008082F00AtanP0_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_042405921608b3c2 : q11EdgeS001G008082F00AtanP1 = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanP1_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP1 = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_042405921608b3c2
  have hBridge2 : q11EdgeS001G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge10 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (259788054734430492169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00AtanP0 * (q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259788054734430492169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (259788054734430492169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F00AtanP0 * (q11EdgeS001G008082F00AtanDown ^ 2)) = q11EdgeS001G008082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00AtanDown ^ 2) 0 q11EdgeS001G008082F00AtanP0 q11EdgeS001G008082F00AtanP1 q11EdgeS001G008082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c20f4df8baa72bba : q11EdgeS001G008082F00AtanP2 = N3.frac (67489833382699453257081646079599570324561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanP2_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP2 = N3.frac (67489833382699453257081646079599570324561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c20f4df8baa72bba
  have hBridge2 : q11EdgeS001G008082F00AtanP1 = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_042405921608b3c2
  have hBridge3 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge10 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259788054734430492169 : Int) * (259788054734430492169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (67489833382699453257081646079599570324561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00AtanP1 * (q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (67489833382699453257081646079599570324561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67489833382699453257081646079599570324561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (67489833382699453257081646079599570324561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F00AtanP1 * (q11EdgeS001G008082F00AtanDown ^ 2)) = q11EdgeS001G008082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00AtanDown ^ 2) 1 q11EdgeS001G008082F00AtanP1 q11EdgeS001G008082F00AtanP2 q11EdgeS001G008082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a61931dfef3ffb38 : q11EdgeS001G008082F00AtanP3 = N3.frac (17533052528842319776180968139541584888710832378202262298862809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanP3_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP3 = N3.frac (17533052528842319776180968139541584888710832378202262298862809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a61931dfef3ffb38
  have hBridge2 : q11EdgeS001G008082F00AtanP2 = N3.frac (67489833382699453257081646079599570324561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c20f4df8baa72bba
  have hBridge3 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge10 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67489833382699453257081646079599570324561 : Int) * (259788054734430492169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17533052528842319776180968139541584888710832378202262298862809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00AtanP2 * (q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (17533052528842319776180968139541584888710832378202262298862809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17533052528842319776180968139541584888710832378202262298862809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17533052528842319776180968139541584888710832378202262298862809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F00AtanP2 * (q11EdgeS001G008082F00AtanDown ^ 2)) = q11EdgeS001G008082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00AtanDown ^ 2) 2 q11EdgeS001G008082F00AtanP2 q11EdgeS001G008082F00AtanP3 q11EdgeS001G008082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0eb84c9ad936187c : q11EdgeS001G008082F00AtanP4 = N3.frac (4554877610024533525482364245823779144248428172111547456463883810666732182879842721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanP4_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP4 = N3.frac (4554877610024533525482364245823779144248428172111547456463883810666732182879842721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0eb84c9ad936187c
  have hBridge2 : q11EdgeS001G008082F00AtanP3 = N3.frac (17533052528842319776180968139541584888710832378202262298862809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a61931dfef3ffb38
  have hBridge3 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge10 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17533052528842319776180968139541584888710832378202262298862809 : Int) * (259788054734430492169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4554877610024533525482364245823779144248428172111547456463883810666732182879842721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00AtanP3 * (q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (4554877610024533525482364245823779144248428172111547456463883810666732182879842721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4554877610024533525482364245823779144248428172111547456463883810666732182879842721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4554877610024533525482364245823779144248428172111547456463883810666732182879842721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F00AtanP3 * (q11EdgeS001G008082F00AtanDown ^ 2)) = q11EdgeS001G008082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00AtanDown ^ 2) 3 q11EdgeS001G008082F00AtanP3 q11EdgeS001G008082F00AtanP4 q11EdgeS001G008082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4794514d2e49ac01 : q11EdgeS001G008082F00AtanP5 = N3.frac (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanP5_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP5 = N3.frac (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4794514d2e49ac01
  have hBridge2 : q11EdgeS001G008082F00AtanP4 = N3.frac (4554877610024533525482364245823779144248428172111547456463883810666732182879842721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0eb84c9ad936187c
  have hBridge3 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge10 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4554877610024533525482364245823779144248428172111547456463883810666732182879842721 : Int) * (259788054734430492169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00AtanP4 * (q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F00AtanP4 * (q11EdgeS001G008082F00AtanDown ^ 2)) = q11EdgeS001G008082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00AtanDown ^ 2) 4 q11EdgeS001G008082F00AtanP4 q11EdgeS001G008082F00AtanP5 q11EdgeS001G008082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea42caa5cc8a96a1 : q11EdgeS001G008082F00AtanP6 = N3.frac (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanP6_exact : (q11EdgeS001G008082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G008082F00AtanP6 = N3.frac (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea42caa5cc8a96a1
  have hBridge2 : q11EdgeS001G008082F00AtanP5 = N3.frac (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4794514d2e49ac01
  have hBridge3 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16117942013 : Int) * (16117942013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (259788054734430492169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F00AtanDown ^ 2) = (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanDown) := pow_two q11EdgeS001G008082F00AtanDown
  have hBridge10 : (q11EdgeS001G008082F00AtanDown ^ 2) = N3.frac (259788054734430492169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1183302793861685461742699424026390687000171067145566732691930934874185083770725785422009539373342151849 : Int) * (259788054734430492169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F00AtanP5 * (q11EdgeS001G008082F00AtanDown ^ 2)) = N3.frac (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F00AtanP5 * (q11EdgeS001G008082F00AtanDown ^ 2)) = q11EdgeS001G008082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F00AtanDown ^ 2) 5 q11EdgeS001G008082F00AtanP5 q11EdgeS001G008082F00AtanP6 q11EdgeS001G008082F00AtanP5_exact hBridge19
def q11EdgeS001G008082F00AtanSeries : QI := ⟨((553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Rat) / (45045 * 2 ^ 507)), ((553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G008082F00AtanShifted : QI := ⟨((553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Rat) / (45045 * 2 ^ 507)), ((553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G008082F00AtanPositive : QI := ⟨((554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471 : Rat) / (859165191650390625 * 2 ^ 507)), ((554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G008082F00AtanValue : QI := ⟨((1694882173687 : Rat) / 1099511627776), ((1694882173689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_12190e4957d657d1 : q11EdgeS001G008082F00AtanSeries.lo = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2b93d3d990244c6 : q11EdgeS001G008082F00AtanSeries.hi = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanSeries_exact : atser q11EdgeS001G008082F00AtanRatio = q11EdgeS001G008082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082F00AtanRatio q11EdgeS001G008082F00AtanDown q11EdgeS001G008082F00AtanUp q11EdgeS001G008082F00AtanH0 q11EdgeS001G008082F00AtanP6 q11EdgeS001G008082F00AtanSeries
    q11EdgeS001G008082F00AtanDown_exact q11EdgeS001G008082F00AtanUp_exact q11EdgeS001G008082F00AtanH0_exact q11EdgeS001G008082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00AtanDown = N3.frac (16117942013) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082F00AtanUp = N3.frac (32235884027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082F00AtanH0 = N3.frac (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3037d40b491ef79
  have hBridge7 : q11EdgeS001G008082F00AtanP6 = N3.frac (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea42caa5cc8a96a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16117942013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16117942013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16117942013 : Int) * (8735286614104686926928633959885698046118912896586502902733085113313463448231120077235353590352982547870053975546394563597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (140794843113074451799754890354740249215372037769779119424708045072979938150784220826919510522860728908170526637036907567274886700761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanH0) = N3.frac (140794843113074451799754890354740249215372037769779119424708045072979938150784220826919510522860728908170526637036907567274886700761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16117942013 : Int) * (307407930979144064547017737854299639649832475099063783244087440530733376503227871128938059945062488472000872266894603370481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) = N3.frac (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) / (13 : Rat)) = N3.frac (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((140794843113074451799754890354740249215372037769779119424708045072979938150784220826919510522860728908170526637036907567274886700761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanH0) - ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) / (13 : Rat))) = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((140794843113074451799754890354740249215372037769779119424708045072979938150784220826919510522860728908170526637036907567274886700761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4954783205858150344741961010818036634602795458810976488916602391575946506842723534181660496463235154853191033283227076708047113918253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (553184193600956643312443168109032082607992972777283022185558924553782290870465983177401255974094577372660258279643907147500821342668143244330877474411196437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanH0) + ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) / (13 : Rat))) = N3.frac (553184193600956643312443168109032082607992972777283022185558924553782290870465983177401255974094577372660258279643907147500821342668143244330877474411196437) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32235884027 : Int) * 549755813888 - (16117942013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G008082F00AtanUp - q11EdgeS001G008082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((553184193600956643312443168109032082607992972777283022185558924553782290870465983177401255974094577372660258279643907147500821342668143244330877474411196437 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanH0) + ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F00AtanUp - q11EdgeS001G008082F00AtanDown)) = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082F00AtanSeries.lo = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12190e4957d657d1
  have hBridge52 : q11EdgeS001G008082F00AtanSeries.hi = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2b93d3d990244c6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanH0) - ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) / (13 : Rat))) = q11EdgeS001G008082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanH0) + ((q11EdgeS001G008082F00AtanDown * q11EdgeS001G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F00AtanUp - q11EdgeS001G008082F00AtanDown)) = q11EdgeS001G008082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c118198a43a1c3d : q11EdgeS001G008082F00AtanShifted.lo = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c0135403c02fa67 : q11EdgeS001G008082F00AtanShifted.hi = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanShifted_exact : atanS q11EdgeS001G008082F00AtanReduced = q11EdgeS001G008082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082F00AtanReduced q11EdgeS001G008082F00AtanRatio q11EdgeS001G008082F00AtanIndex q11EdgeS001G008082F00AtanSeries q11EdgeS001G008082F00AtanShifted
    q11EdgeS001G008082F00AtanIndex_exact q11EdgeS001G008082F00AtanRatio_exact q11EdgeS001G008082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00AtanSeries.lo = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12190e4957d657d1
  have hBridge5 : q11EdgeS001G008082F00AtanSeries.hi = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2b93d3d990244c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082F00AtanSeries.lo) = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082F00AtanSeries.hi) = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082F00AtanShifted.lo = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c118198a43a1c3d
  have hBridge17 : q11EdgeS001G008082F00AtanShifted.hi = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c0135403c02fa67
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082F00AtanSeries.lo) = q11EdgeS001G008082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082F00AtanSeries.hi) = q11EdgeS001G008082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_56bcfd06873a7770 : q11EdgeS001G008082F00AtanPositive.lo = N3.frac (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50cceece05bc7dd9 : q11EdgeS001G008082F00AtanPositive.hi = N3.frac (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F00AtanPositive_exact : atanP q11EdgeS001G008082F00AtanMagnitude = q11EdgeS001G008082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082F00AtanMagnitude q11EdgeS001G008082F00AtanReduced q11EdgeS001G008082F00AtanShifted q11EdgeS001G008082F00AtanPositive
    q11EdgeS001G008082F00AtanReduced_exact q11EdgeS001G008082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00AtanMagnitude = N3.frac (3633605611228523025549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (3633605611228523025549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3527074233003523025548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082F00AtanShifted.lo = N3.frac (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c118198a43a1c3d
  have hBridge24 : q11EdgeS001G008082F00AtanShifted.hi = N3.frac (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c0135403c02fa67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (553184193618122068538149206935031111809168897611565932749077433524784576667136499531788016515881587676919901326628087336998350801692246523685557749267378197 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F00AtanShifted.hi) = N3.frac (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (553184193600956643278106520492435100718931182972314028307761552024222223802273928603779946681674503280781351039153687524368207482015379602744110974957703147 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F00AtanShifted.lo) = N3.frac (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082F00AtanPositive.lo = N3.frac (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56bcfd06873a7770
  have hBridge46 : q11EdgeS001G008082F00AtanPositive.hi = N3.frac (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50cceece05bc7dd9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F00AtanShifted.hi) = q11EdgeS001G008082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F00AtanShifted.lo) = q11EdgeS001G008082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082F00AtanValue_exact : atanI q11EdgeS001G008082F00AtanArgument = q11EdgeS001G008082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082F00AtanArgument q11EdgeS001G008082F00AtanMagnitude q11EdgeS001G008082F00AtanPositive q11EdgeS001G008082F00AtanValue
    q11EdgeS001G008082F00AtanMagnitude_exact q11EdgeS001G008082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00AtanArgument = N3.frac (3633605611228523025549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (3633605611228523025549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633605611228523025549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F00AtanPositive.lo = N3.frac (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56bcfd06873a7770
  have hBridge10 : q11EdgeS001G008082F00AtanPositive.hi = N3.frac (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50cceece05bc7dd9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694882173687 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104864460530745708733324872931037998649924517211042323043642027468465705559476701502073565825219878681157580745724262311407716133960526025686278454078545742201263275114496 rfl
  have hInt13 : (554912056328035621677918446287778452168665029606271744944520644085238750089440948787827064448165401882668045729649045438920880222068115913341660888354487424977506585257471 : Int) * 1099511627776 < ((1694882173687 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255120597898652998626890287942006932530736227329997358211911829162125961576872334935223556510767310671532093781926966689105446271091738452065634449396654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G008082F00AtanPositive.lo) = N3.frac (1694882173687) 1099511627776 := root129_rdn_cert (1694882173687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694882173689 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104864463229876188801474024069837322346204559519318440802474795053907823612949335009590465998848693140252442121937135560791595500576055080767513866618687210190240871350271 rfl
  have hInt17 : (554912056328363026183732247282642197015628415336464985966263255240129357142585756243282422797469566124534298001780382138946469695011488080853638450683201716917352575556097 : Int) * 1099511627776 ≤ (1694882173689 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255120595199522518558741136803207608834456185021721240453079061576683843523399701427706656337138496212437232405714093439721566904476209396984399036856512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G008082F00AtanPositive.hi) = N3.frac (1694882173689) 1099511627776 := root129_rup_cert (1694882173689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082F00AtanValue.lo = N3.frac (1694882173687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082F00AtanValue.hi = N3.frac (1694882173689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694882173687 : Int) * 1099511627776 = (1694882173687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082F00AtanPositive.lo) = q11EdgeS001G008082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694882173689 : Int) * 1099511627776 = (1694882173689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082F00AtanPositive.hi) = q11EdgeS001G008082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082F00 : EV := ⟨⟨((355307686319 : Rat) / 1099511627776), ((355307686323 : Rat) / 1099511627776)⟩, ⟨((2344438938485 : Rat) / 2199023255552), ((2344438938487 : Rat) / 2199023255552)⟩, ⟨((1694882173687 : Rat) / 1099511627776), ((1694882173689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082F00AtU_exact : edge q11EdgeS001G008082F00U q11EdgeS001G008082Y = q11EdgeS001G008082F00 := by
  refine q11Edge082_exact q11EdgeS001G008082F00U q11EdgeS001G008082Y q11EdgeS001G008082F00LogArgument q11EdgeS001G008082F00AtanArgument q11EdgeS001G008082F00LogValue q11EdgeS001G008082F00AtanValue q11EdgeS001G008082F00
    q11EdgeS001G008082F00LogArgument_exact q11EdgeS001G008082F00AtanArgument_exact q11EdgeS001G008082F00LogValue_exact q11EdgeS001G008082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F00U = N3.frac (3633605611228523025549) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (3633605611228523025549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633605611228523025549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082F00LogValue.lo = N3.frac (2344438938485) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082F00LogValue.hi = N3.frac (2344438938487) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2344438938485 : Int) * (2199023255552 : Int) = (2344438938485 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) = N3.frac (2344438938485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2344438938487 : Int) * (2199023255552 : Int) = (2344438938487 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) = N3.frac (2344438938487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082F00AtanValue.lo = N3.frac (1694882173687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082F00AtanValue.hi = N3.frac (1694882173689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2344438938485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145415682933 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) - (1 : Rat)) = N3.frac (145415682933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633605611228523025549 : Int) * (145415682933 : Int) * (2752586254046476700638521589760000 : Int) = (528383241465976568889123242255217 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) - (1 : Rat))) = N3.frac (528383241465976568889123242255217) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1694882173687 : Int) * (4300916021947619844747689984 : Int) = (564244168412062311767421875 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.lo) = N3.frac (564244168412062311767421875) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((528383241465976568889123242255217 : Int) * 4300916021947619844747689984 + (564244168412062311767421875 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (889499509249696448420273242255217 : Int) * 2752586254046476700638521589760000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.lo)) = N3.frac (889499509249696448420273242255217) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2344438938487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145415682935 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) - (1 : Rat)) = N3.frac (145415682935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550517250809295340127704317952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633605611228523025549 : Int) * (145415682935 : Int) * (550517250809295340127704317952000 : Int) = (105676648294648756022316057661263 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) - (1 : Rat))) = N3.frac (105676648294648756022316057661263) (550517250809295340127704317952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1694882173689 : Int) * (4300916021947619844747689984 : Int) = (564244168412728132881328125 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.hi) = N3.frac (564244168412728132881328125) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550517250809295340127704317952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550517250809295340127704317952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((105676648294648756022316057661263 : Int) * 4300916021947619844747689984 + (564244168412728132881328125 : Int) * 550517250809295340127704317952000) * (550517250809295340127704317952000 : Int) = (177899901851477957031126057661263 : Int) * 550517250809295340127704317952000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.hi)) = N3.frac (177899901851477957031126057661263) (550517250809295340127704317952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (355307686319 : Int) * 2752586254046476700638521589760000 ≤ (889499509249696448420273242255217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2350122438846760328375546404667392 rfl
  have hInt80 : (889499509249696448420273242255217 : Int) * 1099511627776 < ((355307686319 : Int)+1) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402463815199716372262975185092607 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.lo))) = N3.frac (355307686319) 1099511627776 := root129_rdn_cert (355307686319 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550517250809295340127704317952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((355307686323 : Int)-1) * 550517250809295340127704317952000 < (177899901851477957031126057661263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510255374725730732530747297497087 rfl
  have hInt84 : (177899901851477957031126057661263 : Int) * 1099511627776 ≤ (355307686323 : Int) * 550517250809295340127704317952000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40261876083564607596957020454912 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.hi))) = N3.frac (355307686323) 1099511627776 := root129_rup_cert (355307686323 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082F00.g.lo = N3.frac (355307686319) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (355307686319 : Int) * 1099511627776 = (355307686319 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.lo))) = q11EdgeS001G008082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082F00.g.hi = N3.frac (355307686323) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (355307686323 : Int) * 1099511627776 = (355307686323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F00AtanValue.hi))) = q11EdgeS001G008082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082F00.l.lo = N3.frac (2344438938485) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2344438938485 : Int) * 2199023255552 = (2344438938485 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.lo) = q11EdgeS001G008082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082F00.l.hi = N3.frac (2344438938487) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2344438938487 : Int) * 2199023255552 = (2344438938487 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F00LogValue.hi) = q11EdgeS001G008082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082F00.a.lo = N3.frac (1694882173687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694882173687 : Int) * 1099511627776 = (1694882173687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082F00AtanValue.lo = q11EdgeS001G008082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082F00.a.hi = N3.frac (1694882173689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694882173689 : Int) * 1099511627776 = (1694882173689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082F00AtanValue.hi = q11EdgeS001G008082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082F00_exact : edge (q11EdgeS001G008082X + frequencyEdge 0) q11EdgeS001G008082Y = q11EdgeS001G008082F00 := by
  rw [q11EdgeS001G008082F00U_exact]
  exact q11EdgeS001G008082F00AtU_exact

end Li2Lean.P0.Q11Data
end
